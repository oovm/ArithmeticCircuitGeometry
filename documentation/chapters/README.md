# ACGN 讲义目录

《电路、熵谱与变分演化》（Arithmetic Circuit Geometry Notes）。每讲以一个可算的
小例子起步，依次给出定义、命题、证明、改变一条假设后的结果；章末放概念题、
实验和形式化注意事项。正文不插入工程清单。

状态：目录已定稿，第 3 讲已有[两位相等性试读](./03-ports-and-protocols.md)。

## 前言　同一个比特放在哪里

Alice 的一个比特，Bob 必须复述：共桌接线、分桌禁言、共享硬币、一次性信道，
四种"一比特"承担不同任务。

## 上卷　静态几何与守恒律

| 讲 | 主题 | 锚点 | Blueprint ID | 状态 |
| --- | --- | --- | --- | --- |
| 0 | 批处理与渐近分析 | `#lecture-0` | `batch.overhead` | 索引就绪 |
| 1 | 白盒电路与熵 | `#lecture-1` | `algebra.collapse` | 索引就绪 |
| 2 | 黑盒电路与熵谱 | `#lecture-2` | `spectrum.two-axis` | 索引就绪 |
| 3 | 端口与协议 | `#lecture-3` | `protocol.eq.oneway`, `protocol.closure` | 索引就绪 |
| 4 | 三角不等式与欧几里得空间 | `#lecture-4` | `geometry.star.three` | 索引就绪 |
| 5 | 全局守恒与局部耗散 | `#lecture-5` | `dynamics.chain`, `adder.carry`, `mason.degree` | 索引就绪 |

## 下卷　动态鞅流与变分极值

| 讲 | 主题 | 锚点 | Blueprint ID | 状态 |
| --- | --- | --- | --- | --- |
| 6 | 熵鞅与停时 | `#lecture-6` | `dynamics.chain`, `dynamics.stop.bounded` | 待写 |
| 7 | 熵鞅变法与变分极值 | `#lecture-7` | `spectrum.two-axis`, `variation.compact` | 待写 |

## 终章　算术电路几何能见证什么

"矩阵相乘"、"分布式计算矩阵乘法"、"从给定张量资源构造矩阵乘法"三题并排；
给出尚缺的桥接命题，不把研究方向写成已证数论结论。

## 写作约定

- 命题引用一律走 [../blueprint/index.json](../blueprint/index.json) 的 ID；
  页面不得自行推断某个数学命题已获证明。
- 每讲的实验数据来自 TS `acg` 的 `acg.result/v1` 输出，前端按原文件读取。
