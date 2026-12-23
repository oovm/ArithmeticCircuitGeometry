# ACGN 讲义目录

《电路、熵谱与变分演化》（Arithmetic Circuit Geometry Notes）。每讲以一个可算的
小例子起步，依次给出定义、命题、证明、改变一条假设后的结果；章末放概念题、
实验和形式化注意事项。正文不插入工程清单。

**开课路线。** 从[前言：三个端口输出相同，发生了几次通讯？](./00-interface.md)开始。只学过集合、函数和计数的读者，可以先做[第 3 讲判等](./03-ports-and-protocols.md)和[第 4 讲转发](./04-relay.md)，再读第 5 讲的守恒与散耗。第 0–2 讲建立批处理和熵的定量工具。第 6、7 讲按需补充概率与优化。讲次是索引，不规定先修关系。

每题先写目标、接口、时序和允许的通讯，再给协议、反例与用量。图中的布局只用于阅读。三端度量、CAT(0)、欧氏坐标与连续极值各列选读；跳过全部几何选读仍可完成主线。

## 上卷　可区分状态、协议与守恒律

| 讲 | 主题 | 锚点 | Blueprint ID | 状态 |
| --- | --- | --- | --- | --- |
| 0 | 批处理与渐近分析 | `#lecture-0` | `batch.overhead` | 索引就绪 |
| 1 | 白盒电路与熵 | `#lecture-1` | `algebra.collapse` | 索引就绪 |
| 2 | 黑盒电路与熵谱 | `#lecture-2` | `spectrum.two-axis` | 索引就绪 |
| 3 | [端口与协议](./03-ports-and-protocols.md) | `#lecture-3` | `protocol.eq.oneway`, `protocol.closure` | 试读 |
| 4 | [先收到，才能转发](./04-relay.md) | `#lecture-4` | `protocol.observation`, `protocol.closure` | 正文与习题 |
| 5 | [全局守恒与局部散耗](./05-conservation.md) | `#lecture-5` | `dynamics.chain`, `adder.carry` | 正文与习题 |

## 下卷　动态鞅流与变分极值

| 讲 | 主题 | 锚点 | Blueprint ID | 状态 |
| --- | --- | --- | --- | --- |
| 6 | 熵鞅与停时 | `#lecture-6` | `dynamics.chain`, `dynamics.stop.bounded` | 待写 |
| 7 | [在合法协议中求最优](./07-optimization.md) | `#lecture-7` | `variation.finite` | 正文与习题 |

## 选读：按问题选择工具

| 选读 | 另需的假设 | Blueprint ID |
| --- | --- | --- |
| [三端中转、四端反例与坐标](./04-geometry.md) | 先看对称转发，再分别检验平方中点条件和欧氏表示 | `geometry.star.three`, `geometry.four-ports` |
| 算术中的局部与整体约束 | 域上多项式、形式导数及非零性 | `mason.degree` |
| 连续优化 | 给出非空紧可行集和连续目标；坐标盒是一个例子 | `variation.compact` |

## 终章　算术电路几何能见证什么

"矩阵相乘"、"分布式计算矩阵乘法"、"从给定张量资源构造矩阵乘法"三题并排；
给出尚缺的桥接命题，不把研究方向写成已证数论结论。

## 写作约定

- 命题引用一律走 [../blueprint/index.json](../blueprint/index.json) 的 ID；
  页面不得自行推断某个数学命题已获证明。
- 每讲的实验数据来自 TS `acg` 的 `acg.result/v1` 输出，前端按原文件读取。
