//! `acg.case/v1` 输入与 `acg.result/v1` 输出（工程文档 §3）。
//!
//! 拒绝未知协议、未声明端口、消息越界、缺失必要字段和不支持的版本。
//! 有限枚举输出 `checked-finite` 或 `counterexample`，超出范围返回 `inconclusive`。

use serde::{Deserialize, Serialize};

pub const CASE_SCHEMA: &str = "acg.case/v1";
pub const RESULT_SCHEMA: &str = "acg.result/v1";

/// 检查范围三态。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Scope {
    CheckedFinite,
    Counterexample,
    Inconclusive,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Task {
    pub kind: String,
    pub width: u32,
    pub output: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Model {
    pub rounds: u32,
    pub randomness: String,
    pub error: String,
    pub cost: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Protocol {
    pub from: String,
    pub to: String,
    pub encode: String,
    pub decode: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Case {
    pub schema: String,
    pub id: String,
    pub claim: String,
    pub ports: Vec<String>,
    pub task: Task,
    pub model: Model,
    pub protocol: Protocol,
}

impl Case {
    /// 结构校验：只接受当前版本声明支持的字段组合。
    pub fn validate(&self) -> Result<(), String> {
        if self.schema != CASE_SCHEMA {
            return Err(format!("不支持的 schema 版本 {:?}", self.schema));
        }
        if self.ports != vec!["A".to_string(), "B".to_string()] {
            return Err(format!("未声明端口组合 {:?}", self.ports));
        }
        if self.task.kind != "eq.bits" {
            return Err(format!("不支持的任务类型 {:?}", self.task.kind));
        }
        if self.task.width == 0 || self.task.width > 8 {
            return Err(format!("位宽 {} 超出有限枚举范围", self.task.width));
        }
        if self.task.output != "B" {
            return Err(format!("输出端口 {:?} 非法", self.task.output));
        }
        if self.model.rounds != 1
            || self.model.randomness != "none"
            || self.model.error != "exact"
            || self.model.cost != "worst-bits"
        {
            return Err("仅支持单轮、无随机、精确、worst-bits 模型".to_string());
        }
        if self.protocol.from != "A" || self.protocol.to != "B" {
            return Err("首版仅支持 A 到 B 的单向协议".to_string());
        }
        match self.protocol.encode.as_str() {
            "identity" | "first-bit" => {}
            other => return Err(format!("未知协议 encode {other:?}")),
        }
        if self.protocol.decode != "equals" {
            return Err(format!("未知协议 decode {:?}", self.protocol.decode));
        }
        if self.claim != "protocol.eq.oneway" {
            return Err(format!("未知命题 {:?}", self.claim));
        }
        Ok(())
    }

    /// 把协议展开成编码表：`identity` 用 `2^width` 个消息，`first-bit` 用两个。
    pub fn encoding_table(&self) -> Vec<usize> {
        let domain = crate::equality::domain_size(self.task.width);
        match self.protocol.encode.as_str() {
            "identity" => (0..domain).collect(),
            "first-bit" => (0..domain)
                .map(|input| (input >> (self.task.width - 1)) & 1)
                .collect(),
            _ => Vec::new(),
        }
    }
}

/// 单个失败输入（含期望值、观察值与消息）。
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Failure {
    pub alice: usize,
    pub bob: usize,
    pub expected: bool,
    pub message: usize,
    pub note: String,
}

/// `acg.result/v1`：回填实例 ID、输入摘要、模型版本、检查范围、最坏代价、
/// 首个失败输入及轨迹。
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Outcome {
    pub schema: String,
    pub id: String,
    pub input_digest: String,
    pub model: String,
    pub scope: Scope,
    pub worst_cost_bits: u32,
    pub first_failure: Option<Failure>,
    pub trace: Vec<String>,
}

impl Outcome {
    pub fn new(case: &Case, encode: &[usize]) -> Self {
        Self {
            schema: RESULT_SCHEMA.to_string(),
            id: case.id.clone(),
            input_digest: crate::digest(encode),
            model: format!(
                "{}|{}|{}|{}",
                case.model.rounds, case.model.randomness, case.model.error, case.model.cost
            ),
            scope: Scope::Inconclusive,
            worst_cost_bits: 0,
            first_failure: None,
            trace: Vec::new(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLE: &str = r#"{
        "schema": "acg.case/v1",
        "id": "eq-2-send-all",
        "claim": "protocol.eq.oneway",
        "ports": ["A", "B"],
        "task": {"kind": "eq.bits", "width": 2, "output": "B"},
        "model": {"rounds": 1, "randomness": "none", "error": "exact", "cost": "worst-bits"},
        "protocol": {"from": "A", "to": "B", "encode": "identity", "decode": "equals"}
    }"#;

    #[test]
    fn sample_fixture_validates() {
        let case: Case = serde_json::from_str(SAMPLE).unwrap();
        case.validate().unwrap();
        assert_eq!(case.encoding_table(), vec![0, 1, 2, 3]);
    }

    #[test]
    fn rejects_unknown_schema_and_ports() {
        let mut case: Case = serde_json::from_str(SAMPLE).unwrap();
        case.schema = "acg.case/v2".to_string();
        assert!(case.validate().is_err());
        let mut case: Case = serde_json::from_str(SAMPLE).unwrap();
        case.ports = vec!["A".to_string(), "C".to_string()];
        assert!(case.validate().is_err());
    }

    #[test]
    fn rejects_missing_fields() {
        let broken = SAMPLE.replace("\"decode\": \"equals\"", "");
        assert!(serde_json::from_str::<Case>(&broken).is_err());
    }
}
