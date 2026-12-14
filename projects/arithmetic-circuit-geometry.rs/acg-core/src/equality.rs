//! 确定性单向相等性协议（蓝图 §1，ACGN 第 3 讲）。
//!
//! 协议形态：Alice 依 `encode` 发一条定长消息，Bob 结合本地输入用任意解码器
//! 给出判定。若两个不同 Alice 输入发出同一消息，Bob 取其一为输入即要求相反
//! 答案，故精确协议必须区分全部 `2^n` 种输入。

/// 输入域大小 `2^width`。
pub fn domain_size(width: u32) -> usize {
    1usize << width
}

/// 相等性真值：`eq(a, b)`，输入按字典序编号。
pub fn truth_value(alice: usize, bob: usize) -> bool {
    alice == bob
}

/// 校验编码表：定义域大小与消息字母表范围。
pub fn validate_encode(encode: &[usize], domain: usize, messages: usize) -> Result<(), String> {
    if encode.len() != domain {
        return Err(format!(
            "编码表长度 {} 与输入域 {domain} 不符",
            encode.len()
        ));
    }
    if let Some(bad) = encode.iter().position(|m| *m >= messages) {
        return Err(format!("输入 {bad} 的消息越界（字母表大小 {messages}）"));
    }
    Ok(())
}

/// 首个相撞输入对（字典序），即 `a1 < a2` 且 `encode[a1] == encode[a2]`。
pub fn first_collision(encode: &[usize]) -> Option<(usize, usize)> {
    for a1 in 0..encode.len() {
        for a2 in (a1 + 1)..encode.len() {
            if encode[a1] == encode[a2] {
                return Some((a1, a2));
            }
        }
    }
    None
}

/// 碰撞给出的对抗见证：同一消息 `message` 下，
/// `(a1, b = a1)` 要求真、`(a2, b = a1)` 要求假，任何解码器至少输掉其一。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AdversarialPair {
    pub keep_true: (usize, usize),
    pub force_false: (usize, usize),
    pub message: usize,
}

pub fn adversarial_pair(encode: &[usize]) -> Option<AdversarialPair> {
    let (a1, a2) = first_collision(encode)?;
    Some(AdversarialPair {
        keep_true: (a1, a1),
        force_false: (a2, a1),
        message: encode[a1],
    })
}

/// 精确重放：给定解码器 `decode(message, bob)`，返回协议判定值。
pub fn replay(
    encode: &[usize],
    decode: &dyn Fn(usize, usize) -> bool,
    alice: usize,
    bob: usize,
) -> bool {
    decode(encode[alice], bob)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identity_encoding_is_injective() {
        let encode = vec![0, 1, 2, 3];
        assert_eq!(first_collision(&encode), None);
        assert!(adversarial_pair(&encode).is_none());
    }

    #[test]
    fn first_bit_encoding_collides_on_zero_zero_zero_one() {
        // 宽度 2、只发首位：00 与 01 相撞于消息 0。
        let encode = vec![0, 0, 1, 1];
        assert_eq!(first_collision(&encode), Some((0, 1)));
        let pair = adversarial_pair(&encode).unwrap();
        assert_eq!(pair.keep_true, (0, 0));
        assert_eq!(pair.force_false, (1, 0));
        assert_eq!(pair.message, 0);
    }

    #[test]
    fn every_decoder_loses_one_of_the_pair() {
        // 两位相等性、一比特消息：16 张编码表 × 16 个解码器全部落空。
        let domain = domain_size(2);
        let mut tables = 0;
        for table in 0..(2usize.pow(domain as u32) as usize) {
            let encode: Vec<usize> = (0..domain).map(|i| (table >> i) & 1).collect();
            let pair = adversarial_pair(&encode).expect("鸽笼原理保证碰撞");
            tables += 1;
            let mut refuted = false;
            for decoder in 0..16usize {
                let decode = |msg_bit: usize, input: usize| -> bool {
                    let key = (msg_bit << 2) | input;
                    (decoder >> key) & 1 == 1
                };
                let d = &decode;
                let observed_true = replay(&encode, d, pair.keep_true.0, pair.keep_true.1);
                let observed_false = replay(&encode, d, pair.force_false.0, pair.force_false.1);
                // 期望值：keep_true 为真，force_false 为假。
                if !observed_true || observed_false {
                    refuted = true;
                    break;
                }
            }
            assert!(refuted, "编码表 {encode:?} 存在通过全部解码器的反例缺失");
        }
        assert_eq!(tables, 16);
    }

    #[test]
    fn validate_rejects_out_of_range_messages() {
        let encode = vec![0, 1, 4, 3];
        assert!(validate_encode(&encode, 4, 4).is_err());
        assert!(validate_encode(&encode, 3, 8).is_err());
        assert!(validate_encode(&[0, 1, 2, 3], 4, 4).is_ok());
    }
}
