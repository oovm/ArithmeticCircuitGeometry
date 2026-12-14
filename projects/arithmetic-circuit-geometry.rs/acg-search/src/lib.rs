//! 有限枚举：把 `encode: {0,1}^n -> {0,..,m-1}` 的全部 `m^(2^n)` 张表扫一遍。
//!
//! 枚举结论只覆盖当前规模，`checked-finite` 不外推到任意规模；
//! 一般下界归 Lean（`protocol.eq.oneway`）。

use acg_core::equality::{adversarial_pair, domain_size};

/// 按字典序枚举全部编码表。`messages.pow(domain)` 增长极快，调用方负责限额。
pub fn enumerate_encodings(domain: usize, messages: usize) -> EncodingIter {
    let total = messages.pow(domain as u32);
    EncodingIter {
        domain,
        messages,
        next: 0,
        total,
    }
}

pub struct EncodingIter {
    domain: usize,
    messages: usize,
    next: usize,
    total: usize,
}

impl Iterator for EncodingIter {
    type Item = Vec<usize>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.next >= self.total {
            return None;
        }
        let mut code = self.next;
        let mut table = vec![0usize; self.domain];
        for slot in table.iter_mut().rev() {
            *slot = code % self.messages;
            code /= self.messages;
        }
        self.next += 1;
        Some(table)
    }
}

/// 一次扫描的汇总：表数、是否全部存在碰撞、首个碰撞见证。
#[derive(Debug, Clone)]
pub struct SweepReport {
    pub tables: usize,
    pub all_collide: bool,
    pub first_table: Option<Vec<usize>>,
}

/// 扫描 `width` 位相等性、`bits` 比特定长消息的全部编码。
pub fn sweep(width: u32, bits: u32) -> SweepReport {
    let domain = domain_size(width);
    let messages = 1usize << bits;
    let mut tables = 0;
    let mut all_collide = true;
    let mut first_table = None;
    for encode in enumerate_encodings(domain, messages) {
        tables += 1;
        if adversarial_pair(&encode).is_none() {
            all_collide = false;
        } else if first_table.is_none() {
            first_table = Some(encode);
        }
    }
    SweepReport {
        tables,
        all_collide,
        first_table,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn two_bit_one_message_sixteen_tables_all_collide() {
        // 工程文档 §3 的独立对照：16 张编码表全部存在相撞输入。
        let report = sweep(2, 1);
        assert_eq!(report.tables, 16);
        assert!(report.all_collide);
        assert!(report.first_table.is_some());
    }

    #[test]
    fn two_bit_two_message_allows_injective() {
        // 两位消息空间足够：恒等编码无碰撞。
        let report = sweep(2, 2);
        assert_eq!(report.tables, 256);
        assert!(!report.all_collide);
    }

    #[test]
    fn enumeration_is_lexicographic() {
        let mut iter = enumerate_encodings(2, 2);
        assert_eq!(iter.next(), Some(vec![0, 0]));
        assert_eq!(iter.next(), Some(vec![0, 1]));
        assert_eq!(iter.next(), Some(vec![1, 0]));
        assert_eq!(iter.next(), Some(vec![1, 1]));
        assert_eq!(iter.next(), None);
    }
}
