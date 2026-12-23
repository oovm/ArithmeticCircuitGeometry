# ATG 应用的论文导读

[教材目录](../chapters/README.md) · [补充推导与习题](./README.md)

以下列出第三部分各节用到的[研究原稿](https://github.com/openai/math)、阅读位置和结论范围。有的直接使用算术张量几何，有的通过高度不等式或周期定理间接使用。先看正文算例能证明什么，再查原稿还用了哪些步骤。

<a id="09-arithmetic-tensors"></a>

## 从普通绝对值到同时近似

[一个很大的整数，怎么会离零很近？](../chapters/09-arithmetic-tensors.md) · 有理数 $12/5$ 的乘积公式可以直接验算。等边三角形上对角张量的精确取值用 EGT 定理 1.1、5.3；允许两类误差的例子用 ATG 定理 1.1 和推论 1.2。受控的是求和中至少一项的加权边长，不能随意换成运行时间。

- [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf)
- [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)

<a id="09b-powerful"></a>

## 并排的强数

[相邻的强数能有几个？](../chapters/09b-powerful.md) · 若 u² − 2v² = 1，换成 3u + 4v 和 2u + 3v，展开平方可知差仍是 1，v 的偶性也保留。正文中的无穷多对由此得到。至于连续三个，原文定理 1.1 还包括间隔二；第五、六节建立张量几何与区间上的乘积公式，后面另有计算机辅助的格搜索。

- [The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions](https://github.com/openai/math/blob/main/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf)

<a id="10-abc"></a>

## 整数的高度

[素因子只算一次，能管住和的大小吗？](../chapters/10-abc.md) · 多项式例子见推演 10。整数稿第 7–8 页及 §§9–12 讲了辨认位置的直接方法，所用的比较定理见阿代尔比较稿附录 A。要读带显式常数的另一路证明，见 Vojta 稿与三标记直线的特化。三处接近分别对应 a/c、1−a/c 和 c/a 的分子。

- [The abc conjecture](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf)
- [Adelic comparison for tensors and Hodge filtrations](https://github.com/openai/math/blob/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf)
- [Vojta’s conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf)

<a id="10b-powers"></a>

## 从有限性到排除

[有了上界，离排除所有反例还有多远？](../chapters/10b-powers.md) · 对指数 3、3、4，取 ε = 1/22，则 (11/12)(1+ε) = 23/24。若使用 abc 界，就有 $C\le K C^{23/24}$，所以 $C\le K^{24}$。这一步只给出上界。Beal 稿第 3 页和 §4 调用绝对谱高度不等式；高度稿第 4、24 页追溯到同时阿代尔比较与窗口乘积公式。

- [Beal’s conjecture and primes of order three](https://github.com/openai/math/blob/main/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf)
- [Absolute spectral height inequalities on the projective line](https://github.com/openai/math/blob/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)
- [Simultaneous adelic comparison and arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf)

<a id="10c-periods"></a>

## 从指数到沿途积分

[知道指数值，能找回原来的数吗？](../chapters/10c-periods.md) · 复数版 Schanuel 稿首页写出沿 u = exp(tz) 积分的做法。这里的路径可以随 z 改变，不能直接把所有这些积分当成代数数上的经典周期。另一篇 p 进版本在第 7 页说明，比较不同标记上的方程时如何用到 ATG；其中指数函数有收敛范围。

- [Schanuel’s conjecture](https://github.com/openai/math/blob/main/preprints/Schanuels-conjecture-December-11-2026/paper.pdf)
- [The p-adic Schanuel conjecture](https://github.com/openai/math/blob/main/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/paper.pdf)

<a id="10d-zeta-values"></a>

## 一条等式能走多远

[为什么把 ζ 的奇数值单独拿出来？](../chapters/10d-zeta-values.md) · 奇数 ζ 值稿第 3 页明确调用周期稿定理 7.3 的轨道界。周期稿第 3 页说明如何用 ATG 比较滤过。把一条关系推广到轨道后，仍需研究这条轨道能有多大。另一个用例是 Mumford–Tate 稿第 2 页：对同一阿贝尔簇，来自复数和各个素数的对称性如何对应？

- [Algebraic independence of odd zeta values](https://github.com/openai/math/blob/main/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf)
- [Monodromy and algebraic relations among periods](https://github.com/openai/math/blob/main/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf)
- [The Mumford–Tate conjecture for abelian varieties](https://github.com/openai/math/blob/main/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/paper.pdf)

<a id="11-dedekind"></a>

## 为什么偏差要持续

[素数的分布和零点有什么关系？](../chapters/11-dedekind.md) · 由差积得到的初等模型见推演 11。原文 §2 先讲通常的 ζ 函数，§3 转入任意数域，§§4–5、9–12 将素数计数与张量比较联系起来，§§13–20 构造可以保留的数位。这里研究的是零点位置，和前面那些正整数处的特殊值是两件事。

- [The extended Riemann hypothesis for Dedekind zeta functions](https://github.com/openai/math/blob/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf)

<a id="11b-curves"></a>

## 在曲线上作加法

[怎样从一个有理点算出下一个？](../chapters/11b-curves.md) · 切线斜率为 27/10，第三个横坐标是 (27/10)² − 6 = 129/100。纵坐标在翻转后是 −383/1000。这个例子只演示如何造点，没有计算整条曲线的秩。BSD 稿处理有理数域上椭圆曲线的秩等式，第 11、63 和 107 页说明它用到的限制族与固定的比较方式。下列其他论文分别研究椭圆曲线及其对称幂的零点、数域上阿贝尔簇的 Tate–Shafarevich 群有限性。后二者各有独立论证，不能从秩等式直接推出。

- [On the Birch and Swinnerton-Dyer Conjecture for elliptic curves over ℚ](https://github.com/openai/math/blob/main/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf)
- [The Riemann hypothesis for elliptic curves over ℚ and their symmetric powers](https://github.com/openai/math/blob/main/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf)
- [Finiteness of Tate–Shafarevich groups of abelian varieties over number fields](https://github.com/openai/math/blob/main/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf)
