# ACGN · 算术电路几何

**[Markdown 教材目录](./chapters/README.md)** · [从导读开始](./chapters/00-interface.md) · [补充推导与习题](./notes/README.md) · [ATG 应用的论文导读](./notes/reading.md)

第一次接触熵和熵谱，建议连读两节：

1. [白盒电路与熵](./chapters/01-circuits.md)：从三根输出线出发，用双向转换算出唯一的熵值。
2. [黑盒电路与熵谱](./chapters/02-spectrum.md)：从两条去程线和一条回程线出发，找出所有满足约定的熵函数。

下面是证明状态与代码索引。`blueprint/index.json` 的 `chapter` 对应补充推导编号；教材中的应用和选读小节不改变定理编号。

## 状态定义

| 状态 | 含义 |
| --- | --- |
| `planned` | 命题与假设已在蓝图定稿，尚无机器核验证明 |
| `paper` | 纸面证明已写出且可复核 |
| `checked-lean` | 已构建具体声明、核对量词与常数、记录工具链与公理检查 |

升为 `checked-lean` 前须核对量词、常数和模型；若只证明特例，给特例独立 ID。
声明变化或假设失配时撤回原验证标记。实验结果（`acg.result/v1`）可以关联同一
ID，但不改变证明状态。

## 索引

- [blueprint/index.json](./blueprint/index.json)：机器可读的定理索引。
- [chapters/README.md](./chapters/README.md)：教材目录。
- [references.bib](./references.bib)：文献库。

## 按问题导入

`import ACG` 提供基础、资源代数、协议和有限链。只处理可见记录与恢复条件可用 `ACG.Protocol.Observation`。

在固定的资源理论 `R` 中，以下三个表达式各有不同的类型：

| 表达式 | 数学含义 |
| --- | --- |
| `S : EntropyFunction R` | 熵函数，包含 `R → ℝ` 的函数及其满足单调性、并行可加性、空资源取 0、标准资源取 1 的证明 |
| `S X : ℝ` | 选定熵函数 `S` 后，对象 `X` 的熵值 |
| `Spectrum R X : Set ℝ` | 固定 `X`，让 `S` 遍历全部熵函数所得的取值集合 |

| 需要的结论 | 另行导入 |
| --- | --- |
| 两方精确判等 | `ACG.Applications.Equality` |
| 伪度量上的三端中转界 | `ACG.Geometry` |
| 平方中点条件和四端反例 | `ACG.Geometry.CAT0` |
| 有限候选中能否找到全局最优协议 | `ACG.Variational` |
| 锚定坐标盒上的连续极值 | `ACG.Variational.CoordinateBox` |
| 全部专题 | `ACG.All` |

## 复核方法

```shell
# 在 projects/arithmetic-circuit-geometry.lean/acg 下
lake build +ACG           # 只构建默认入口及其依赖
lake build ACGTest        # 包括导入边界、选读、应用和公理检查
```

`ACGTest/M0.lean` 中的 `#print axioms` 输出只允许
`[propext, Classical.choice, Quot.sound]`。
