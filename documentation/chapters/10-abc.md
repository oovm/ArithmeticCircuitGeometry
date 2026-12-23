# 第 10 讲　从多项式重数到整数 abc

$1+8=9$。三个数的乘积为 $72=2^3 3^2$，每个素数只算一次，得到 $\operatorname{rad}(72)=6$。为什么加法关系可能限制一个乘积里重复出现的素因子？

## 先算一个可以看清全部步骤的例子

在有理系数多项式中取

$$
A=T^2,\qquad B=1-T^2,\qquad C=1,\qquad A+B=C.
$$

构造 $W=A'B-AB'=2T$。$T$ 在 $A$ 中出现两次，在 $W$ 中仍出现一次。$T-1,T+1$ 在 $B$ 中都只出现一次，不要求它们整除 $W$。

更一般地，设 $A,B,C$ 是两两互素的非零有理系数多项式，$A+B=C$，且不全为常数。此时 $W\ne0$：否则 $(A/B)'=0$，在特征零下 $A/B$ 为常数，与互素和非常数条件矛盾。由乘积求导，若 $P^e$ 整除 $A$，则 $P^{e-1}$ 整除 $A'$，也整除 $W$。对 $B$ 同理。对 $C$ 则改写 $W=A'C-AC'$。

每个不可约因子只出现在三者之一，于是

$$
\deg(ABC)-\deg\operatorname{rad}(ABC)
\le \deg W\le \deg A+\deg B-1.
$$

这里多项式的根基取所有不同首一不可约因子的乘积。消去两项，再把次数最大的多项式移到等式右边（必要时改变符号），得到 Mason–Stothers 界

$$
\max(\deg A,\deg B,\deg C)\le\deg\operatorname{rad}(ABC)-1.
$$

例中两边都是 2。**练习：** 在特征 $p$ 下把 $T^2$ 改成 $T^p$ 会怎样？**解：** $A'=B'=0$，无法再用一个非零的 $W$ 容纳局部因子。

## 整数问题需要重新构造什么

整数 abc 的目标是：对每个 $\varepsilon>0$，存在只依赖于它的常数 $K_\varepsilon$，使所有互素正整数 $a+b=c$ 都满足

$$
c\le K_\varepsilon\operatorname{rad}(abc)^{1+\varepsilon}.
$$

单个 $c>\operatorname{rad}(abc)$ 的例子不能否定它。要否定它，须固定一个 $\varepsilon$ 让比值无界。整数上也没有可以直接照搬的上述多项式求导步骤。

[《The abc conjecture》](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf)给了多条论证。这里读引言第 7–8 页及 §§9–12 的**经典不等式直接证明**。先从相隔很远的高度上选取三元组，构造各素位都能用于比较的矩阵和张量。对累加前后的对象 $U,U'$，选择泛函增量足够小的一步。然后把选出的张量 $C_*$ 依次插入不同位置。例如三份时有

$$
C_*\otimes U\otimes U,\quad U\otimes C_*\otimes U,\quad U\otimes U\otimes C_*.
$$

关键限制是只在指定站点记录插入位置。对相同的构造 $X_m$，局部估计经原文引用的[阿代尔比较定理](https://github.com/openai/math/blob/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf)（附录 A，定理 A.1）给出 $H(X_m)\le mH(U)+O(1)$；另一边要证明解码位置所增加的泛函值在扣除误差后仍能超过这项常数。读原文时应分别找到位置如何读出、误差的两个矩阵秩如何控制、常数对哪些参数一致。若每个站点一开始都能读到位置，问题就变了。

这里给出多项式证明和整数论文的阅读路线。`mason.degree` 只登记辅助多项式的次数上界与改写恒等式。整数论文中的有效界（定理 A）还调用截断 Vojta 不等式，不能由上面的次数计算推出。

下一讲：[一个偏离临界线的零点怎样进入有限比较](./11-dedekind.md)。
