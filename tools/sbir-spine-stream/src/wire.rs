use crate::{bad, model::*, R};
use std::io::{Read, Write};
pub const MAGIC: &[u8; 16] = b"SBIRPACK\x01\0\0\0\0\0\0\0";
pub fn emit(
    out: &mut dyn Write,
    pack: &mut Option<&mut dyn Write>,
    mut n: Node,
    id: u32,
    body: &[u8],
    s: &mut String,
) -> R<()> {
    line(n, id, body, s)?;
    out.write_all(s.as_bytes())?;
    out.write_all(b"\n")?;
    if let Some(w) = pack {
        if n[0] == META {
            w.write_all(MAGIC)?
        }
        let mut tail = body;
        match n[0] {
            NS | NAT | STR | META | DECL => {
                n[2] = u32::try_from(body.len()).map_err(bad)?;
                n[3] = 0
            }
            CONST => {
                n[2] = u32::try_from(body.len() / 4).map_err(bad)?;
                n[3] = 0;
                if n[2] == 1 {
                    n[3] = u32::from_le_bytes(body.try_into().unwrap());
                    tail = &[]
                }
            }
            _ => (),
        }
        for v in n {
            w.write_all(&v.to_le_bytes())?
        }
        w.write_all(tail)?;
        w.write_all(&[0; 15][..(16 - tail.len() % 16) % 16])?
    }
    Ok(())
}
pub fn unpack(input: &mut dyn Read, out: &mut dyn Write, max: usize) -> R<()> {
    let mut b = [0; 16];
    input.read_exact(&mut b)?;
    if &b != MAGIC {
        return Err(bad("invalid SBIRPACK version"));
    }
    let mut counts = [1u32, 1, 0];
    let mut s = String::new();
    let mut first = true;
    loop {
        if input.read(&mut b[..1])? == 0 {
            if first {
                return Err(bad("missing pack header"));
            }
            break;
        }
        input.read_exact(&mut b[1..])?;
        let n: Node =
            std::array::from_fn(|i| u32::from_le_bytes(b[i * 4..i * 4 + 4].try_into().unwrap()));
        if (n[0] == META) != first {
            return Err(bad("misplaced pack header"));
        }
        first = false;
        let len = match n[0] {
            NS | NAT | STR | DECL | META => n[2] as usize,
            CONST if n[2] > 1 => (n[2] as usize)
                .checked_mul(4)
                .ok_or_else(|| bad("length overflow"))?,
            _ => 0,
        };
        if len > max {
            return Err(bad("pack record exceeds budget"));
        }
        let mut body = vec![0; len];
        input.read_exact(&mut body)?;
        input.read_exact(&mut b[..(16 - len % 16) % 16])?;
        if n[0] == CONST && n[2] == 1 {
            body.extend(n[3].to_le_bytes())
        }
        let id = if n[0] <= STR {
            let c = &mut counts[family(n[0])];
            let id = *c;
            *c = c.checked_add(1).ok_or_else(|| bad("ID overflow"))?;
            id
        } else {
            0
        };
        line(n, id, &body, &mut s)?;
        writeln!(out, "{s}")?
    }
    out.flush()
}
