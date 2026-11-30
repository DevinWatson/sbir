//! Content-Addressed Artifact Store (`CasStore`).
//!
//! Action key formula:
//! `key = SHA-256("SBIR-CAS-v1" || module_name || full_hash || sorted_dep_closure_hashes || sbprof_hash || toolchain_id)`
//!
//! Storage layout:
//! `<store_dir>/objects/<aa>/<hex>/blob`
//! `<store_dir>/objects/<aa>/<hex>/meta.json`
//! `<store_dir>/objects/<aa>/<hex>/sbih` (when `.sbih` digest is supplied)

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use sbir_format::sha256::Sha256;

use crate::json::{parse_json, JsonValue};
use crate::sbih::{from_hex, sha256_bytes, to_hex};

/// Compute the deterministic CAS action key.
pub fn compute_action_key(
    module_name: &str,
    full_hash: &str,
    dep_closure_hashes: &[String],
    sbprof_hash: &str,
    toolchain_id: &str,
) -> String {
    let mut sorted_deps = dep_closure_hashes.to_vec();
    sorted_deps.sort();

    let mut h = Sha256::new();
    h.update(b"SBIR-CAS-v1");
    h.update(b"\0");
    h.update_u32_le(module_name.len() as u32);
    h.update(module_name.as_bytes());
    h.update_u32_le(full_hash.len() as u32);
    h.update(full_hash.as_bytes());
    h.update_u32_le(sorted_deps.len() as u32);
    for dep in &sorted_deps {
        h.update_u32_le(dep.len() as u32);
        h.update(dep.as_bytes());
    }
    h.update_u32_le(sbprof_hash.len() as u32);
    h.update(sbprof_hash.as_bytes());
    h.update_u32_le(toolchain_id.len() as u32);
    h.update(toolchain_id.as_bytes());

    to_hex(&h.finalize())
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CasMetadata {
    pub key: String,
    pub blob_sha256: String,
    pub size_bytes: u64,
    pub sbih_hash: Option<String>,
}

#[derive(Debug, Clone)]
pub struct CasStore {
    root: PathBuf,
}

impl CasStore {
    pub fn new(root: impl AsRef<Path>) -> Self {
        Self {
            root: root.as_ref().to_path_buf(),
        }
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    fn object_dir(&self, key: &str) -> Result<PathBuf, String> {
        let _ = from_hex(key)?;
        let hex = key.trim().to_ascii_lowercase();
        let prefix = &hex[..2];
        Ok(self.root.join("objects").join(prefix).join(&hex))
    }

    pub fn contains(&self, key: &str) -> Result<bool, String> {
        let dir = self.object_dir(key)?;
        Ok(dir.join("blob").is_file() && dir.join("meta.json").is_file())
    }

    pub fn put(
        &self,
        key: &str,
        artifact_bytes: &[u8],
        sbih_hash: Option<&str>,
    ) -> Result<CasMetadata, String> {
        let dir = self.object_dir(key)?;
        let hex_key = key.trim().to_ascii_lowercase();
        if let Some(s) = sbih_hash {
            let _ = from_hex(s)?;
        }

        fs::create_dir_all(&dir)
            .map_err(|e| format!("failed to create CAS dir {}: {}", dir.display(), e))?;

        let blob_sha256 = to_hex(&sha256_bytes(artifact_bytes));
        let size_bytes = artifact_bytes.len() as u64;

        let blob_path = dir.join("blob");
        fs::write(&blob_path, artifact_bytes)
            .map_err(|e| format!("failed to write blob {}: {}", blob_path.display(), e))?;

        if let Some(s) = sbih_hash {
            let sbih_path = dir.join("sbih");
            fs::write(&sbih_path, s.trim().to_ascii_lowercase().as_bytes())
                .map_err(|e| format!("failed to write sbih {}: {}", sbih_path.display(), e))?;
        }

        let mut meta_map = BTreeMap::new();
        meta_map.insert("key".to_string(), JsonValue::Str(hex_key.clone()));
        meta_map.insert("blob_sha256".to_string(), JsonValue::Str(blob_sha256.clone()));
        meta_map.insert("size_bytes".to_string(), JsonValue::Int(size_bytes as i64));
        if let Some(s) = sbih_hash {
            meta_map.insert(
                "sbih_hash".to_string(),
                JsonValue::Str(s.trim().to_ascii_lowercase()),
            );
        } else {
            meta_map.insert("sbih_hash".to_string(), JsonValue::Null);
        }

        let meta_path = dir.join("meta.json");
        let meta_json = JsonValue::Object(meta_map).to_pretty_string();
        fs::write(&meta_path, meta_json.as_bytes())
            .map_err(|e| format!("failed to write meta {}: {}", meta_path.display(), e))?;

        Ok(CasMetadata {
            key: hex_key,
            blob_sha256,
            size_bytes,
            sbih_hash: sbih_hash.map(|s| s.trim().to_ascii_lowercase()),
        })
    }

    pub fn get(&self, key: &str) -> Result<(Vec<u8>, CasMetadata), String> {
        let dir = self.object_dir(key)?;
        let meta_path = dir.join("meta.json");
        let blob_path = dir.join("blob");

        let meta_text = fs::read_to_string(&meta_path)
            .map_err(|e| format!("CAS miss or unreadable metadata {}: {}", meta_path.display(), e))?;
        let meta_val = parse_json(&meta_text)?;

        let recorded_key = meta_val
            .get("key")
            .and_then(JsonValue::as_str)
            .ok_or("missing 'key' in meta.json")?
            .to_string();
        let recorded_sha = meta_val
            .get("blob_sha256")
            .and_then(JsonValue::as_str)
            .ok_or("missing 'blob_sha256' in meta.json")?
            .to_string();
        let recorded_size = meta_val
            .get("size_bytes")
            .and_then(JsonValue::as_u64)
            .ok_or("missing 'size_bytes' in meta.json")?;
        let recorded_sbih = meta_val
            .get("sbih_hash")
            .and_then(JsonValue::as_str)
            .map(ToString::to_string);

        let bytes = fs::read(&blob_path)
            .map_err(|e| format!("CAS unreadable blob {}: {}", blob_path.display(), e))?;

        if bytes.len() as u64 != recorded_size {
            return Err(format!(
                "CAS integrity failure for {}: size mismatch (expected {}, got {})",
                recorded_key,
                recorded_size,
                bytes.len()
            ));
        }

        let actual_sha = to_hex(&sha256_bytes(&bytes));
        if actual_sha != recorded_sha {
            return Err(format!(
                "CAS integrity failure for {}: sha256 mismatch (expected {}, got {})",
                recorded_key, recorded_sha, actual_sha
            ));
        }

        Ok((
            bytes,
            CasMetadata {
                key: recorded_key,
                blob_sha256: recorded_sha,
                size_bytes: recorded_size,
                sbih_hash: recorded_sbih,
            },
        ))
    }
}
