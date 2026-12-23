# ACGN 讲义目录

《电路、熵谱与变分演化》（Arithmetic Circuit Geometry Notes）按四篇顺读：**电路与代数 ACG → 几何 → ATG 与数论应用 → 动态 ACG**。每篇先提出一个前面例子还没回答的问题，再引入下一种工具。

从[前言：三个端口输出相同，发生了几次通讯？](./00-interface.md)开始。先分清输出相等、接口可读、通讯次数与独立自由度。对应命题：`protocol.observation`。

## 第一篇　电路与代数 ACG

给定电路、接口与允许的代数操作，怎样证明一份协议已是最优？先做一遍构造、下界和取等证明。只需集合、函数、计数和初等极限，端口不带坐标。

| 讲 | 主题 | 本讲要会做的事 | 对应命题 |
| --- | --- | --- | --- |
| <a id="lecture-0"></a>0 | [批处理与渐近分析](./00-batches.md) | 算出构造与提取的两种平均极限 | `batch.overhead` |
| <a id="lecture-1"></a>1 | [可逆电路和局部输出](./01-circuits.md) | 用合法转换和熵函数证明下界 | `algebra.basic`、`algebra.collapse` |
| <a id="lecture-2"></a>2 | [两个方向都能取等吗](./02-spectrum.md) | 找全两轴模型的熵函数，比较构造量与提取量 | `spectrum.two-axis` |
| <a id="lecture-3"></a>3 | [端口与协议](./03-ports-and-protocols.md) | 排除所有过短的定长消息 | `protocol.observation`、`protocol.eq.oneway` |
| <a id="lecture-4"></a>4 | [先收到，才能转发](./04-relay.md) | 用时序证明轮数下界，导出定向中转界 | `protocol.observation`、`protocol.closure` |
| <a id="lecture-5"></a>5 | [全局守恒与局部散耗](./05-conservation.md) | 区分整数位权、可恢复性、散耗熵和批量取整 | `protocol.observation`、`adder.carry`、`batch.overhead` |
| <a id="lecture-6"></a>6 | [在合法协议中求最优](./06-optimization.md) | 证明三元素排序最少平均比较 $8/3$ 次 | `variation.finite` |

## 第二篇　从中转不等式到几何

回到第 4 讲。定向转发什么时候给出距离？三端半周长什么时候只是下界，什么时候是一个代数对象的精确取值？先学一般度量，再为有相应结构的问题引入欧氏表示。平方中点与连续极值各有额外前提。

| 讲 | 主题 | 本讲要会做的事 | 对应命题或文献 |
| --- | --- | --- | --- |
| <a id="lecture-7"></a>7 | [端口距离需要什么假设](./07-geometry.md) | 证明三端星形界，用四端反例检验 CAT(0) 假设 | `geometry.star.three`、`geometry.four-ports`；选读 `variation.compact` |
| <a id="lecture-8"></a>8 | [从对角张量到几何张量泛函](./08-tensor-geometry.md) | 区分一个相等约束和三个独立边指标 | EGT 定理 1.1、4.3、5.3 |

## 第三篇　算术张量几何（ATG）与数论应用

第 8 讲处理精确变换。若不同素位和通常绝对值下允许不同的误差，还能比较同一个对象吗？本篇先讲 ATG 的比较工具，再读两项应用。第 10、11 讲各有一段可独立完成的初等证明和一段研究论文导读。

| 讲 | 主题 | 本讲要会做的事 | 对应命题或文献 |
| --- | --- | --- | --- |
| <a id="lecture-9"></a>9 | [两种误差能互相抵消吗](./09-arithmetic-tensors.md) | 检查分母、整除、范数和求和项数 | ATG 定理 1.1、推论 1.2、§16 |
| <a id="lecture-10"></a>10 | [从多项式重数到整数 abc](./10-abc.md) | 证明多项式次数界，追踪整数论证中插入位置的作用 | `mason.degree`（部分引理）；abc 原文 §§9–12 |
| <a id="lecture-11"></a>11 | [从素数整除到 Dedekind ζ 的零点问题](./11-dedekind.md) | 证明行列式不等式，解释取幂为何不够 | Dedekind ζ 的 ERH 原文 §§2–5、9–20 |

## 第四篇　动态 ACG

重新打开第 6 讲的比较树。这一次沿着问答历史逐步观察：每步实际消去了多少候选？平均还要问几次？本篇直接使用第一篇的协议和熵函数，另外引入条件概率与期望。

| 讲 | 主题 | 本讲要会做的事 | 对应命题 |
| --- | --- | --- | --- |
| <a id="lecture-12"></a>12 | [一次运行中还剩多少种可能](./12-dynamics.md) | 区分实际下降和条件平均下降，构造补偿鞅 | `dynamics.chain`（确定性部分） |
| <a id="lecture-13"></a>13 | [什么时候可以停，最少要问几次](./13-stopping.md) | 证明有界停时下界，解释 $8/3-\log_2 6$ 的差额 | `dynamics.stop.bounded`（Lean 待完成）、`variation.finite` |

[定理索引](../blueprint/index.json)只登记各条陈述的验证范围。讲次是阅读顺序，形式化状态按命题判断；引用外部论文的章节附有原文链接。需要单独导入某项证明时，见[Lean 模块说明](../README.md)。
