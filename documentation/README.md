# ACG 文档与形式化蓝图

本目录承载两类内容：`chapters/` 是讲义《电路、熵谱与变分演化》（ACGN）正文，
`blueprint/` 是定理索引与形式化对应。讲次是展示位置，Lean 全名是证明位置，
二者允许独立变化，靠稳定的 Blueprint ID 连接。

**读书顺序。** [电路与代数 ACG](./chapters/00-batches.md) → [几何](./chapters/07-geometry.md) → [ATG 与数论应用](./chapters/09-arithmetic-tensors.md) → [动态 ACG](./chapters/12-dynamics.md)。[从前言开始](./chapters/00-interface.md)。讲义先完成静态上下界，再增加几何、算术和时间方面的假设。Lean 按命题实际所需的模块导入。

## 状态定义

| 状态 | 含义 |
| --- | --- |
| `planned` | 命题与假设已在蓝图定稿，尚无机器核验证明 |
| `paper` | 讲义完成且可复核 |
| `checked-lean` | 已构建具体声明、核对量词与常数、记录工具链与公理检查 |

升为 `checked-lean` 前须核对量词、常数和模型；若只证明特例，给特例独立 ID。
声明变化或假设失配时撤回原验证标记。实验结果（`acg.result/v1`）可以关联同一
ID，但不改变证明状态。

## 索引

- [blueprint/index.json](./blueprint/index.json)：机器可读的定理索引。
- [chapters/README.md](./chapters/README.md)：讲义目录与锚点。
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
