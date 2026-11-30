use crate::{
    bad,
    json::{quote, J},
    R,
};
use std::fmt::Write;
pub type Node = [u32; 4];
pub const NS: u32 = 1;
pub const NN: u32 = 2;
pub const SUCC: u32 = 3;
pub const MAX: u32 = 4;
pub const IMAX: u32 = 5;
pub const PARAM: u32 = 6;
pub const BVAR: u32 = 7;
pub const SORT: u32 = 8;
pub const CONST: u32 = 9;
pub const APP: u32 = 10;
pub const LAM: u32 = 11;
pub const PI: u32 = 12;
pub const LET: u32 = 13;
pub const PROJ: u32 = 14;
pub const NAT: u32 = 15;
pub const STR: u32 = 16;
pub const LIST: u32 = 17;
pub const DECL: u32 = 18;
pub const META: u32 = 19;
pub fn arity(k: u32) -> usize {
    match k {
        NS | NN | SUCC | PARAM | SORT => 1,
        MAX | IMAX | CONST | APP | LAM | PI | PROJ | LIST => 2,
        LET => 3,
        _ => 0,
    }
}
pub fn family(k: u32) -> usize {
    if k <= NN {
        0
    } else if k <= PARAM {
        1
    } else {
        2
    }
}
/// Walk every reference in a declaration, including mutual blocks and rules.
/// 'all' is a name reference list, whereas the outer 'ctors' holds objects.
pub fn refs(j: &mut J, f: &mut impl FnMut(bool, &str, u32) -> R<u32>) -> R<()> {
    if let J::Obj(m) = j {
        for (k, v) in m {
            match k.as_str() {
                "type" | "value" | "rhs" => *v = J::num(f(true, k, v.nat()?)?),
                "name" | "induct" | "ctor" => *v = J::num(f(false, k, v.nat()?)?),
                "all" | "ctors" | "levelParams" => {
                    if let J::Arr(items) = v {
                        for it in items {
                            if matches!(it, J::Obj(_)) {
                                refs(it, f)?
                            } else {
                                *it = J::num(f(false, k, it.nat()?)?)
                            }
                        }
                    } else {
                        return Err(bad("expected reference array"));
                    }
                }
                _ => refs(v, f)?,
            }
        }
    } else if let J::Arr(a) = j {
        for v in a {
            refs(v, f)?
        }
    }
    Ok(())
}
pub fn members(j: &J) -> R<Vec<u32>> {
    if let Ok(ind) = j.field("inductive") {
        let mut out = vec![];
        for k in ["types", "ctors", "recs"] {
            for v in ind.field(k)?.arr()? {
                out.push(v.field("name")?.nat()?)
            }
        }
        Ok(out)
    } else {
        let (_, v) = j
            .obj()?
            .first_key_value()
            .ok_or_else(|| bad("empty declaration"))?;
        Ok(vec![v.field("name")?.nat()?])
    }
}
/// Wire IDs here are per namespace. Variable bodies are UTF-8 or LE u32
/// universe IDs (for CONST). The same routine serves text emit and unpack.
pub fn line(n: Node, id: u32, body: &[u8], s: &mut String) -> R<()> {
    let [k, a, b, c] = n;
    s.clear();
    match k{
        NS=>{write!(s,"{{\"in\":{id},\"str\":{{\"pre\":{a},\"str\":").unwrap();quote(s,std::str::from_utf8(body).map_err(bad)?);s.push_str("}}")},
        NN=>write!(s,"{{\"in\":{id},\"num\":{{\"pre\":{a},\"i\":{}}}}}",u64::from(b)|(u64::from(c)<<32)).unwrap(),
        SUCC|PARAM=>write!(s,"{{\"il\":{id},\"{}\":{a}}}",if k==SUCC{"succ"}else{"param"}).unwrap(),
        MAX|IMAX=>write!(s,"{{\"il\":{id},\"{}\":[{a},{b}]}}",if k==MAX{"max"}else{"imax"}).unwrap(),
        SORT|BVAR=>write!(s,"{{\"ie\":{id},\"{}\":{a}}}",if k==SORT{"sort"}else{"bvar"}).unwrap(),
        CONST=>{write!(s,"{{\"ie\":{id},\"const\":{{\"name\":{a},\"us\":[").unwrap();for (i,ch) in body.chunks_exact(4).enumerate(){if i>0{s.push(',')}write!(s,"{}",u32::from_le_bytes(ch.try_into().unwrap())).unwrap()}s.push_str("]}}")},
        APP=>write!(s,"{{\"ie\":{id},\"app\":{{\"fn\":{a},\"arg\":{b}}}}}").unwrap(),
        LAM|PI=>write!(s,"{{\"ie\":{id},\"{}\":{{\"name\":0,\"binderInfo\":\"default\",\"type\":{a},\"body\":{b}}}}}",if k==LAM{"lam"}else{"forallE"}).unwrap(),
        LET=>write!(s,"{{\"ie\":{id},\"letE\":{{\"name\":0,\"type\":{a},\"value\":{b},\"body\":{c},\"nondep\":false}}}}").unwrap(),
        PROJ=>write!(s,"{{\"ie\":{id},\"proj\":{{\"typeName\":{a},\"struct\":{b},\"idx\":{c}}}}}").unwrap(),
        NAT|STR=>{write!(s,"{{\"ie\":{id},\"{}\":",if k==NAT{"natVal"}else{"strVal"}).unwrap();quote(s,std::str::from_utf8(body).map_err(bad)?);s.push('}')},
        DECL|META=>s.push_str(std::str::from_utf8(body).map_err(bad)?),
        _=>return Err(bad("unknown wire record"))
    }
    Ok(())
}
