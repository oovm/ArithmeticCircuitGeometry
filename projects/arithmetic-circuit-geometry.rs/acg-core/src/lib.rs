//! ACG 有限实例的语义核心：结构校验、协议执行、精确重放与反例证书。
//!
//! 约定（工程文档 §3）：输入按字典序枚举、高位在前；`eq.bits` 的位序为
//! 高位在前；左端 `A` 先发，右端 `B` 输出。小规模枚举不能替代对任意规模的
//! 证明——一般下界归 Lean，这里只生成可复核的有限证据。

pub mod adder;
pub mod case;
pub mod equality;

pub use case::{Case, Outcome};
pub use equality::{AdversarialPair, adversarial_pair, first_collision};

/// 实例内容摘要：对编码表做 FNV-1a，供结果回填与跨语言核对。
pub fn digest(encode: &[usize]) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for value in encode {
        for byte in value.to_le_bytes() {
            hash ^= byte as u64;
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
    format!("{hash:016x}")
}
