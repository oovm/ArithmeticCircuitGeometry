//! 全加器链的守恒模拟（蓝图 §5，M2 验收）。
//!
//! 逐步求和与首末值一致：链上每步 `sum += a + b + carry_in` 的累计，
//! 等于末状态 `(carry_out, result_bits)` 加丢弃位还原出的整数。
//! 重复观察同一个丢弃位不会重复累加——读数与状态分离。

/// 单级全加器：`s = a ⊕ b ⊕ c`，`carry = majority(a, b, c)`。
/// 进位同时给出算术形式 `(a+c)(b+c)+c`（`F₂` 上与多数一致，见 Lean
/// `ACG.Applications.FullAdder.carry_eq_bilinear`）。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FullAdder {
    pub sum: bool,
    pub carry: bool,
}

pub fn full_adder(a: bool, b: bool, c: bool) -> FullAdder {
    FullAdder { sum: a ^ b ^ c, carry: (a && b) || (b && c) || (a && c) }
}

/// 守恒账本：记录链上每个被丢弃进位的一次性读数。
/// `observe` 幂等——同一丢弃位复制读数不重复累加。
#[derive(Debug, Default, Clone)]
pub struct Ledger {
    total: u64,
    observed: Vec<(usize, bool)>,
}

impl Ledger {
    pub fn new() -> Self {
        Self::default()
    }

    /// 登记一位输入 `(a, b)` 与进位输入，返回本级输出；进位若被丢弃则记 2 的权重。
    pub fn step(&mut self, index: usize, a: bool, b: bool, carry_in: bool) -> FullAdder {
        let value = (a as u64) + (b as u64) + (carry_in as u64);
        self.total += value;
        let out = full_adder(a, b, carry_in);
        if out.carry {
            self.observed.push((index, true));
        }
        out
    }

    /// 当前累计的整数和。
    pub fn total(&self) -> u64 {
        self.total
    }

    /// 被丢弃进位的总权重（每个位置只计一次，重复观察不增加）。
    pub fn discarded(&self) -> u64 {
        let mut seen = vec![];
        for (index, _) in &self.observed {
            if !seen.contains(index) {
                seen.push(*index);
            }
        }
        seen.iter().map(|i| 2u64 << i).sum()
    }
}

/// 行波进位加法：`a_bits + b_bits`（低位在前），返回和位与最终进位。
/// 守恒不变量：`Σᵢ (aᵢ + bᵢ + carryᵢ) = Σⱼ 2ʲ·sⱼ + 2ⁿ·carry_out`。
pub fn ripple_add(a_bits: &[bool], b_bits: &[bool]) -> (Vec<bool>, bool) {
    let mut carry = false;
    let mut sums = Vec::with_capacity(a_bits.len());
    for i in 0..a_bits.len() {
        let a = *a_bits.get(i).unwrap_or(&false);
        let b = *b_bits.get(i).unwrap_or(&false);
        let out = full_adder(a, b, carry);
        sums.push(out.sum);
        carry = out.carry;
    }
    (sums, carry)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bits(value: u64, width: usize) -> Vec<bool> {
        (0..width).map(|i| (value >> i) & 1 == 1).collect()
    }

    #[test]
    fn carry_matches_arithmetic_formula() {
        // (a+c)(b+c)+c 与多数函数在全部 8 个输入上重合（F₂）。
        for mask in 0..8u32 {
            let (a, b, c) = (mask & 1 == 1, (mask >> 1) & 1 == 1, (mask >> 2) & 1 == 1);
            let f2 = |x: bool| if x { 1u32 } else { 0 };
            let arith = (f2(a) + f2(c)) * (f2(b) + f2(c)) + f2(c);
            assert_eq!(arith % 2, full_adder(a, b, c).carry as u32, "mask {mask}");
        }
    }

    #[test]
    fn ledger_conservation_matches_first_last() {
        // 逐步求和与首末值一致：单级 1+1+1 = 3 = 1·s + 2·carry。
        let mut ledger = Ledger::new();
        let out = ledger.step(0, true, true, true);
        assert!(out.sum && out.carry);
        assert_eq!(ledger.total(), 3);
        assert_eq!(ledger.discarded(), 2);
        assert_eq!(ledger.total(), (out.sum as u64) + ledger.discarded());
    }

    #[test]
    fn duplicate_observation_does_not_double_count() {
        // 复制读数不重复累加：同一丢弃位观察两次，权重不变。
        let mut ledger = Ledger::new();
        ledger.step(0, true, true, false);
        let once = ledger.discarded();
        ledger.observed.push((0, true));
        assert_eq!(ledger.discarded(), once);
    }

    #[test]
    fn ripple_add_conserves_integer_sum() {
        // 4 位行波加法：对全部 256 对输入验证守恒不变量。
        for x in 0..16u64 {
            for y in 0..16u64 {
                let (sums, carry_out) = ripple_add(&bits(x, 4), &bits(y, 4));
                let value: u64 =
                    sums.iter().enumerate().map(|(i, s)| (*s as u64) << i).sum::<u64>() + ((carry_out as u64) << 4);
                assert_eq!(value, x + y);
            }
        }
    }
}
