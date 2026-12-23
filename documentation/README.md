# ACGN · 消息走了多远

**[翻开四册故事](./chapters/README.md)**　从[海上亮了三盏灯](./chapters/00-interface.md)开始，或直接去找[画不出的渡口](./chapters/07-geometry.md)、[八和九在等谁](./chapters/09b-powerful.md)、[第一把钥匙就开了门](./chapters/12-dynamics.md)。

[再算一步](./notes/README.md)保留原来的数学推演、习题与实验。[故事背后的论文](./notes/reading.md)逐篇说明第三册所用的研究结果。下面的资料供需要核对定义、证明和形式化状态的读者使用。

## 书名、主题和定理索引

| 册名 | 主题 | 书后推演 |
| --- | --- | --- |
| [一盏灯的极限](./chapters/00-interface.md) | 电路与代数 ACG | 序、0–6 |
| [地图上没有的路](./chapters/07-geometry.md) | 度量几何与张量谱 | 7–8 |
| [整数的另一张脸](./chapters/09-arithmetic-tensors.md) | ATG 与数论 | 9–11、论文出处 |
| [再问一次](./chapters/12-dynamics.md) | 动态 ACG | 12–13 |

第一册里，[《把电影倒过来放》](./chapters/01-circuits.md)讲白盒电路与熵，[《倒不过来的那根线》](./chapters/02-spectrum.md)讲黑盒电路与熵谱。前一篇看两种记录怎样互相还原，后一篇看为什么一条去程线不能替代一条回程线。

`blueprint/index.json` 中的 `chapter` 是书后推演编号。正文标题、主题、推演编号与 Lean 声明分别维护，定理以 Blueprint ID 标识。阅读顺序不规定 Lean 的导入顺序。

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
- [chapters/README.md](./chapters/README.md)：四册故事目录。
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
