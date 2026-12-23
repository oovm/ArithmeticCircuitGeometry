# 原始文献与论文导读

[教材目录](../chapters/README.md) · [补充推导](./README.md)

<a id="history"></a>

## 香农与通信理论

- **继电器与开关电路。** [MIT 生平资料](https://news.mit.edu/2001/shannon)记载了香农的双学位、微分分析机工作和硕士论文。[1938 年发表的论文](https://doi.org/10.1109/T-AIEE.1938.5057767)讨论了布尔代数在开关电路分析与综合中的应用。教材以闭合为 1 演示分配律。Toffoli 门是后来的可逆电路例子。
- **通信的数学理论。** [1948 年原文](https://people.math.harvard.edu/~ctm/home/text/others/shannon/entropy/entropy.pdf)引言讨论通信系统为何要为全部可能消息设计。第 6 节讨论选择、不确定性与熵，第 9 节讨论无噪信道编码。
- **印刷英语的预测与熵。** [1951 年原文](https://www.princeton.edu/~wbialek/rome/refs/shannon_51.pdf)第 3 节给出不同预测实验。第 56 页式 (9) 是记录猜测名次的实验，102 个符号中有 79 个第一次就猜中。紧接着是孪生兄弟的解码设想。[信息](../chapters/00-interface.md)中算出的 217 位来自教材另设的前缀码。

## Strassen 与张量渐近谱

[1969 年的矩阵乘法论文](https://doi.org/10.1007/BF02165411)给出了七次乘法的递归构造。[1988 年的张量渐近谱论文](https://doi.org/10.1515/crll.1988.384.102)研究张量的渐近转换。教材中的信息学三定律是 ACG 对自身框架的表述，引用历史论文时分别标明具体采用的结果。

## 算术张量几何与数论

以下列出第三部分从[算术张量几何](../chapters/09-arithmetic-tensors.md)起用到的[研究原稿](https://github.com/openai/math)、阅读位置和结论范围。有的直接使用算术张量几何，有的通过高度不等式或周期定理间接使用。先看正文算例能证明什么，再查原稿还用了哪些步骤。

<a id="09-arithmetic-tensors"></a>

### 乘积公式与同时近似

[算术张量几何](../chapters/09-arithmetic-tensors.md) · 有理数 $12/5$ 的乘积公式可以直接验算。等边三角形上对角张量的精确取值用 EGT 定理 1.1、5.3；允许两类误差的例子用 ATG 定理 1.1 和推论 1.2。受控的是求和中至少一项的加权边长，不能随意换成运行时间。

- [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf)
- [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)

<a id="09b-powerful"></a>

### 强数与等差数列

[强数与等差数列](../chapters/09b-powerful.md) · 若 u² − 2v² = 1，换成 3u + 4v 和 2u + 3v，展开平方可知差仍是 1，v 的偶性也保留。正文中的无穷多对由此得到。至于连续三个，原文定理 1.1 还包括间隔二；第五、六节建立张量几何与区间上的乘积公式，后面另有计算机辅助的格搜索。

- [The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions](https://github.com/openai/math/blob/main/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf)

<a id="10-abc"></a>

### 整数高度

[abc 猜想](../chapters/10-abc.md) · 多项式例子见推演 10。整数稿第 7–8 页及 §§9–12 讲了辨认位置的直接方法，所用的比较定理见阿代尔比较稿附录 A。要读带显式常数的另一路证明，见 Vojta 稿与三标记直线的特化。三处接近分别对应 a/c、1−a/c 和 c/a 的分子。

- [The abc conjecture](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf)
- [Adelic comparison for tensors and Hodge filtrations](https://github.com/openai/math/blob/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf)
- [Vojta’s conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf)

<a id="10b-powers"></a>

### Beal 猜想与绝对谱高度

[Beal 猜想](../chapters/10b-powers.md) · 对指数 3、3、4，取 ε = 1/22，则 (11/12)(1+ε) = 23/24。若使用 abc 界，就有 $C\le K C^{23/24}$，所以 $C\le K^{24}$。这一步只给出上界。Beal 稿第 3 页和 §4 调用绝对谱高度不等式；高度稿第 4、24 页追溯到同时阿代尔比较与窗口乘积公式。

- [Beal’s conjecture and primes of order three](https://github.com/openai/math/blob/main/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf)
- [Absolute spectral height inequalities on the projective line](https://github.com/openai/math/blob/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)
- [Simultaneous adelic comparison and arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf)

<a id="10c-periods"></a>

### 指数与路径积分

[Schanuel 猜想](../chapters/10c-periods.md) · 复数版 Schanuel 稿首页写出沿 u = exp(tz) 积分的做法。这里的路径可以随 z 改变，不能直接把所有这些积分当成代数数上的经典周期。另一篇 p 进版本在第 7 页说明，比较不同标记上的方程时如何用到 ATG；其中指数函数有收敛范围。

- [Schanuel’s conjecture](https://github.com/openai/math/blob/main/preprints/Schanuels-conjecture-December-11-2026/paper.pdf)
- [The p-adic Schanuel conjecture](https://github.com/openai/math/blob/main/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/paper.pdf)

<a id="10d-zeta-values"></a>

### 奇数 ζ 值与周期轨道

[奇数 ζ 值](../chapters/10d-zeta-values.md) · 奇数 ζ 值稿第 3 页明确调用周期稿定理 7.3 的轨道界。周期稿第 3 页说明如何用 ATG 比较滤过。把一条关系推广到轨道后，仍需研究这条轨道能有多大。另一个用例是 Mumford–Tate 稿第 2 页：对同一阿贝尔簇，来自复数和各个素数的对称性如何对应？

- [Algebraic independence of odd zeta values](https://github.com/openai/math/blob/main/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf)
- [Monodromy and algebraic relations among periods](https://github.com/openai/math/blob/main/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf)
- [The Mumford–Tate conjecture for abelian varieties](https://github.com/openai/math/blob/main/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/paper.pdf)

<a id="11-dedekind"></a>

### 素数计数与零点

[Dedekind ζ 函数](../chapters/11-dedekind.md) · 由差积得到的初等模型见推演 11。原文 §2 先讲通常的 ζ 函数，§3 转入任意数域，§§4–5、9–12 将素数计数与张量比较联系起来，§§13–20 构造可以保留的数位。这里研究的是零点位置，和前面那些正整数处的特殊值是两件事。

- [The extended Riemann hypothesis for Dedekind zeta functions](https://github.com/openai/math/blob/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf)

<a id="11b-curves"></a>

### 椭圆曲线的有理点

[椭圆曲线](../chapters/11b-curves.md) · 切线斜率为 27/10，第三个横坐标是 (27/10)² − 6 = 129/100。纵坐标在翻转后是 −383/1000。这个例子只演示如何造点，没有计算整条曲线的秩。BSD 稿处理有理数域上椭圆曲线的秩等式，第 11、63 和 107 页说明它用到的限制族与固定的比较方式。下列其他论文分别研究椭圆曲线及其对称幂的零点、数域上阿贝尔簇的 Tate–Shafarevich 群有限性。后二者各有独立论证，不能从秩等式直接推出。

- [On the Birch and Swinnerton-Dyer Conjecture for elliptic curves over ℚ](https://github.com/openai/math/blob/main/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf)
- [The Riemann hypothesis for elliptic curves over ℚ and their symmetric powers](https://github.com/openai/math/blob/main/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf)
- [Finiteness of Tate–Shafarevich groups of abelian varieties over number fields](https://github.com/openai/math/blob/main/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf)
