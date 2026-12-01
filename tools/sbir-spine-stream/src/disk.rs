//! All input-sized indexes live in scratch files. A direct-mapped, write-back
//! page cache bounds resident data independently of the largest stream ID.
use crate::{bad, R};
use std::{
    fs::{self, File, OpenOptions},
    io::{BufReader, BufWriter, Read, Seek, SeekFrom, Write},
    path::{Path, PathBuf},
};
pub struct Scratch(pub PathBuf);
impl Scratch {
    pub fn new(parent: &Path) -> R<Self> {
        for i in 0..10000 {
            let p = parent.join(format!("sbir-stream-{}-{i}", std::process::id()));
            match fs::create_dir(&p) {
                Ok(()) => return Ok(Self(p)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
        Err(bad("no scratch directory available"))
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        if let Err(e) = fs::remove_dir_all(&self.0) {
            eprintln!("scratch cleanup {}: {e}", self.0.display())
        }
    }
}
fn file(p: &Path) -> R<File> {
    OpenOptions::new()
        .read(true)
        .write(true)
        .create_new(true)
        .open(p)
}
struct Page {
    number: u64,
    dirty: bool,
    bytes: Box<[u8]>,
}
pub struct Table<const N: usize> {
    file: File,
    pages: Vec<Page>,
    rows: u64,
    bytes: usize,
    len: u64,
}
impl<const N: usize> Table<N> {
    pub fn new(p: &Path, k: &str, budget: usize) -> R<Self> {
        let rows = (16384 / (4 * N)).max(1);
        let bytes = rows * 4 * N;
        let pages = (0..(budget / bytes).max(1))
            .map(|_| Page {
                number: u64::MAX,
                dirty: false,
                bytes: Box::default(),
            })
            .collect();
        Ok(Self {
            file: file(&p.join(k))?,
            pages,
            rows: rows as u64,
            bytes,
            len: 0,
        })
    }
    fn slot(&mut self, id: u32) -> R<(&mut Page, usize)> {
        let pg = u64::from(id) / self.rows;
        let at = (u64::from(id) % self.rows) as usize * N * 4;
        let i = (pg % self.pages.len() as u64) as usize;
        let p = &mut self.pages[i];
        if pg != p.number {
            if p.dirty {
                let off = p.number * self.bytes as u64;
                self.file.seek(SeekFrom::Start(off))?;
                self.file.write_all(&p.bytes)?;
                self.len = self.len.max(off + self.bytes as u64);
                p.dirty = false
            }
            if p.bytes.is_empty() {
                p.bytes = vec![0; self.bytes].into_boxed_slice()
            }
            let off = pg * self.bytes as u64;
            if off < self.len {
                self.file.seek(SeekFrom::Start(off))?;
                self.file.read_exact(&mut p.bytes)?
            } else {
                p.bytes.fill(0)
            }
            p.number = pg;
        }
        Ok((p, at))
    }
    pub fn get(&mut self, id: u32) -> R<[u32; N]> {
        let (p, at) = self.slot(id)?;
        Ok(std::array::from_fn(|i| {
            u32::from_le_bytes(p.bytes[at + i * 4..at + i * 4 + 4].try_into().unwrap())
        }))
    }
    pub fn set(&mut self, id: u32, v: [u32; N]) -> R<()> {
        let (p, at) = self.slot(id)?;
        for (i, w) in v.iter().enumerate() {
            p.bytes[at + i * 4..at + i * 4 + 4].copy_from_slice(&w.to_le_bytes())
        }
        p.dirty = true;
        Ok(())
    }
}
pub struct Blob {
    w: BufWriter<File>,
    r: BufReader<File>,
    len: u64,
}
impl Blob {
    pub fn new(p: &Path) -> R<Self> {
        let f = file(p)?;
        Ok(Self {
            w: BufWriter::with_capacity(262144, f),
            r: BufReader::new(File::open(p)?),
            len: 0,
        })
    }
    pub fn put(&mut self, b: &[u8]) -> R<(u32, u32)> {
        let at = self.len;
        let n = u32::try_from(b.len()).map_err(bad)?;
        self.w.write_all(&n.to_le_bytes())?;
        self.w.write_all(b)?;
        self.len += 4 + u64::from(n);
        Ok((at as u32, (at >> 32) as u32))
    }
    pub fn read(&mut self, lo: u32, hi: u32) -> R<Vec<u8>> {
        let off = u64::from(lo) | (u64::from(hi) << 32);
        if self.len - (self.w.buffer().len() as u64) < off + 4 {
            self.w.flush()?
        }
        self.r.seek(SeekFrom::Start(off))?;
        let mut n = [0; 4];
        self.r.read_exact(&mut n)?;
        let mut data = vec![0; u32::from_le_bytes(n) as usize];
        if self.len - (self.w.buffer().len() as u64) < off + 4 + data.len() as u64 {
            self.w.flush()?;
        }
        self.r.read_exact(&mut data)?;
        Ok(data)
    }
}
pub struct Stack {
    buf: Table<2>,
    n: u32,
}
impl Stack {
    pub fn new(p: &Path, b: usize) -> R<Self> {
        Ok(Self {
            buf: Table::new(p, "work", b)?,
            n: 0,
        })
    }
    pub fn push(&mut self, x: [u32; 2]) -> R<()> {
        self.buf.set(self.n, x)?;
        self.n = self
            .n
            .checked_add(1)
            .ok_or_else(|| bad("work stack overflow"))?;
        Ok(())
    }
    pub fn pop(&mut self) -> R<Option<[u32; 2]>> {
        if self.n == 0 {
            return Ok(None);
        }
        self.n -= 1;
        self.buf.get(self.n).map(Some)
    }
}
pub struct Index {
    heads: Table<1>,
    entries: Table<10>,
    n: u32,
}
impl Index {
    pub fn new(p: &Path, s: &str, b: usize) -> R<Self> {
        Ok(Self {
            heads: Table::new(p, &format!("{s}-heads"), b)?,
            entries: Table::new(p, &format!("{s}-entries"), b)?,
            n: 0,
        })
    }
    pub fn find(&mut self, hash: &[u32; 8]) -> R<Option<u32>> {
        let [mut i] = self.heads.get(hash[0] & 0xfffff)?;
        while i != 0 {
            let e = self.entries.get(i)?;
            if e[..8] == hash[..] {
                return Ok(Some(e[8]));
            }
            i = e[9]
        }
        Ok(None)
    }
    pub fn insert(&mut self, h: [u32; 8], value: u32) -> R<()> {
        let bucket = h[0] & 0xfffff;
        let [next] = self.heads.get(bucket)?;
        let mut e = [0; 10];
        e[..8].copy_from_slice(&h);
        e[8] = value;
        e[9] = next;
        self.n = self
            .n
            .checked_add(1)
            .ok_or_else(|| bad("fingerprint index exhausted"))?;
        self.entries.set(self.n, e)?;
        self.heads.set(bucket, [self.n])
    }
    pub fn remap_values(&mut self, f: &mut impl FnMut(u32) -> R<u32>) -> R<()> {
        for i in 1..=self.n {
            let mut e = self.entries.get(i)?;
            if e[8] != 0 {
                e[8] = f(e[8])?;
                self.entries.set(i, e)?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn eviction_and_sparse_holes() {
        let dir = Scratch::new(&std::env::temp_dir()).unwrap();
        let mut t = Table::<4>::new(&dir.0, "evict", 16384).unwrap();
        for i in [1, 120_000, 2048, 3, 8000] {
            t.set(i, [i; 4]).unwrap();
        }
        for i in [2048, 1, 8000, 3, 120_000] {
            assert_eq!(t.get(i).unwrap(), [i; 4]);
        }
        assert_eq!(t.get(70_001).unwrap(), [0; 4]);
    }
    #[test]
    fn payload_prefix_and_data_on_opposite_flush_boundaries() {
        let dir = Scratch::new(&std::env::temp_dir()).unwrap();
        let mut b = Blob::new(&dir.0.join("blob")).unwrap();
        b.put(&vec![0; 262136]).unwrap();
        let (lo, hi) = b.put(b"next payload").unwrap();
        assert_eq!(b.read(lo, hi).unwrap(), b"next payload");
    }
}
