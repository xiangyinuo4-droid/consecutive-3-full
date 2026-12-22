# 连续两个 3-full 正整数与 Erdős 第 366 题

## No Two Consecutive Positive Integers Are 3-Full

**Yinuo Xiang · 预印本审阅稿**　[上一版署名稿](https://github.com/xiangyinuo4-droid/consecutive-3-full/tree/a1b050269247eae75a6f27af7c5e666840cf8f54/Cubefull) · [原匿名稿](https://github.com/xiangyinuo4-droid/consecutive-3-full/tree/d369f0eefff6d4eb76ceafa69bf0dab6a6c80fe5/Cubefull)

**在英文稿第 3 节所引两篇 OpenAI 预印本的谱高度不等式和局部结果成立的前提下，本文推导出不存在连续两个均为 3-full 的正整数。** 等价地，对每个正整数 $n$，都有素数 $p$ 使 $v_p(n(n+1))\in\{1,2\}$。这里 3-full 指每个素因子的指数至少为 3，按此定义 1 也满足条件。本文研究 Erdős 第 366 题的双 3-full 弱变体，混合的 2-full 与 3-full 原题仍在本稿范围之外。

[**合并审阅版 PDF · 2 页中文说明和 14 页英文论文**](Cubefull-review-Xiang.pdf)

[英文论文 PDF](Cubefull/paper/cubefull.pdf) · [中文审阅说明](Cubefull/paper/guide-zh.pdf) · [LaTeX](Cubefull/paper/cubefull.tex) · [Lean 代码](Cubefull/lean) · [独立复算](Cubefull/checks) · [审计记录](Cubefull/lean/audit.txt)

[下载完整审阅包](https://github.com/xiangyinuo4-droid/consecutive-3-full/raw/refs/heads/main/Cubefull-review.zip) · [下载独立 Lean 工程](https://github.com/xiangyinuo4-droid/consecutive-3-full/raw/refs/heads/main/Cubefull-Lean.zip) · [复现步骤和文献版本](Cubefull/README.md) · [Left to Solve 变体题面](https://lefttosolve.com/p/Erdos366.erdos_366.variants.weaker)

**本次修订**　英文稿第 3.2、3.4 节和附录 B 说明了两处适用条件。每次局部试验的旗标基必须来自 $\mathrm{GL}_2(\mathbb Z)$，在同一标记和有限处对所有频率固定。在三进处，$v(x)>0$ 足以构造整坐标，代入 $r\le 1/2+2v(x)/3$ 还需另证 $\partial x$ 是整元。附录 B.3 给出两个检验这些条件的例子。

第 3.3 节补全配对估计，说明同一实际损失下精细下界相对截断下界的最大增量为 $1/36$。相应证明见 [Paired.lean](Cubefull/lean/Twelve/Paired.lean)、[IntegralFlags.lean](Cubefull/lean/Twelve/IntegralFlags.lean) 和 [Pointwise.lean](Cubefull/lean/Twelve/Pointwise.lean)。[BridgeAudit.lean](Cubefull/lean/Twelve/BridgeAudit.lean) 单独核对上确界、积分和三进边界例子。

本稿用十二次有理映射把相邻条件引入高度比较。在上述前提下，若存在这样的整数对，则 $n+1<2^{54}$。两种独立的整数生成方法在 $[1,2^{54}]$ 内均得到 1,156,359 个 3-full 数，逐项相同，最小间距为 3。

**形式化范围**　[主定理](Cubefull/lean/Twelve/WithNative.lean) `Twelve.Paper.no_pair` 有显式前提 [`PointwiseInput`](Cubefull/lean/Twelve/Average.lean)。附录 B 说明如何从两份预印本推导此前提，这一步尚未在 Lean 中证明。有限计算使用 `native_decide`，需要信任 Lean 编译器。Lean 4.19.0 重建通过，审计脚本核对了 32 处证明引用。请一并审阅定理类型和公理列表。

**贡献披露**　Yinuo Xiang 选定研究问题并指导研究。OpenAI 的 ChatGPT 和 Codex 完成了本文大部分数学推导、项目代码、计算与稿件起草。英文稿首页及文末列出具体分工。预印本仍待独立审阅，尤其是外部结果与 Lean 前提的衔接。

This preprint addresses the two-cubefull variant of Erdős 366 using two cited spectral and local results. Under Yinuo Xiang’s direction, ChatGPT and Codex developed most of the mathematical argument, wrote the code and drafted the manuscript. The Lean project verifies the implication from an explicit pointwise comparison hypothesis. The mixed 2-full / 3-full problem remains outside the scope of this result.

## 早期工作 · Erdős 364、366 与双 3-full 的条件性有限性

**采用本节的 abc 前提，对充分大的正整数 $n$，以下三种情形都不可能出现。** 这里 $k$-full 指每个素因子的指数都至少为 $k$。

- **Erdős 364**　$n,n+1,n+2$ 均为 2-full。
- **Erdős 366**　$n$ 为 2-full 且 $n+1$ 为 3-full。
- **366 的双 3-full 变体**　$n$ 和 $n+1$ 均为 3-full。

数学推导引用下文的外部有效 abc 定理。本仓库的 Lean 证明以标准实数指数版 `StandardABC` 为前提，并证明它与原整数幂版 `ABC` 等价。三个结论都允许阈值以下存在例外。

[单文件复核版](ABCReview.lean) 汇集定义、等价证明、三个有限性定理与公理检查。使用 Lean 和 Mathlib 4.19.0，在完成下文的工程初始化后运行 `lake env lean -DwarningAsError=true ABCReview.lean`。原证明中 $K=0$ 分支的修订可在 [bound_from_abc_estimate](EventualThreeFull.lean#L75-L83) 查看。

**双 3-full 变体的计算范围**　已排除 $AB\le 10000$ 的全部系数对，对 $n$ 没有设置搜索上限。结合下文的显式估计，任何候选都必须满足 $10000<AB\le D<T^{1/191999}$。[两页中文说明](EffectiveThreeFull-zh.pdf) · [整数推导](EffectiveThreeFull.lean) · [计算脚本](verify-3full-10000.gp)

## 沈教授审阅后的修订

[等价证明](ABCEquivalence.lean) · [素因数列表与根基](ABCFactors.lean) · [三个问题的统一推导](ThreeProblems.lean)

### 两种 abc 陈述为什么等价

取互素正整数 $a+b=c$，记 $R=\operatorname{rad}(abc)\ge1$。标准版对每个实数 $\varepsilon>0$ 给出统一实常数 $C>0$，使 $c\le C R^{1+\varepsilon}$。原程序的 ABC 对每个正整数 $k$ 给出统一自然数 $K$，使 $c^k\le K^k R^{k+1}$。

- 从标准版出发，取 $\varepsilon=1/k$，将 $C$ 向上取整，再将不等式两侧取 $k$ 次幂。
- 反过来，对给定的 $\varepsilon>0$，先取 $k$ 使 $1/k<\varepsilon$。取正的 $k$ 次方根后，由 $R\ge1$ 得 $c\le K R^{1+1/k}\le (K+1)R^{1+\varepsilon}$。其中 $K+1$ 保证实常数严格为正。

这里用到了所有正整数 $k$。单独取 $k=4$ 只给出一个特例。Lean 中 abc_iff_standard 连接原始 ABC 与 StandardABC，abc_iff_integer 处理因数列表与 Mathlib 素因子集合的对应。full_iff 验证 $k$-full 定义等价于每个素因子 $p$ 满足 $p^k\mid n$。

### 三个结论的范围

| Lean 定理 | 充分大时排除的情形 |
|---|---|
| erdos366 | $n$ 为 2-full，$n+1$ 为 3-full |
| erdos366_weaker | $n,n+1$ 同为 3-full |
| erdos364 | $n,n+1,n+2$ 同为 2-full |

第 366 题用 $c=n+1$、$R=\operatorname{rad}(nc)$ 得 $R^6<c^5$。取 $k=11$，有 $c^{11}\le K^{11}R^{12}\le K^{11}c^{10}$。双 3-full 直接蕴含混合条件。第 364 题取 $m=n(n+2)$，两端相乘仍为 2-full，中项平方 $m+1=(n+1)^2$ 为 4-full，故适用第 366 题。

这三个 Lean 定理以 StandardABC 为参数。数学上可引用下文所列的外部 abc 结果得到有限性。仓库没有把上游整套证明编入本地工程，也未排除阈值以下的全部解。

### 复核环境

在 VS Code 中打开仓库根目录，使用与 lean-toolchain 一致的 Lean 4.19.0 及 Mathlib v4.19.0。首次运行以下命令。

~~~sh
lake update
lake exe cache get
lake build
~~~

在 EventualThreeFull.lean 的零分支中先明确写出中间结论 hle，再使用正性导出矛盾，避免依赖不同版本对嵌套证明的类型推断。

## Erdős 366 主问题的有效有限性

**对充分大的正整数 $n$，不可能同时有 $n$ 为 2-full 且 $n+1$ 为 3-full。** 这里 $k$-full 表示每个出现的素因子指数至少为 $k$。以下推论直接引用 OpenAI 的显式 abc 估计，阈值以下是否存在一组解仍待解决。[主问题](https://lefttosolve.com/p/Erdos366.erdos_366)

设 $c=n+1$，$R=\operatorname{rad}(nc)$。若两项满足上述条件，由 $\gcd(n,c)=1$ 得

$$
R^6=\operatorname{rad}(n)^6\operatorname{rad}(c)^6\le n^3c^2<c^5.
$$

故 $\log R<\frac56\log c$。对互素三元组 $(1,n,c)$ 使用外部定理 log_radical_bound，取 $\eta=1/6$。令 $W=2^{384000}$、$L=2^{W^{50}}$、$H=2^{L^3}$。当 $\log c\ge H$ 时，该定理给出 $\frac56\log c<\log R$，矛盾。因此每个解都满足 $n+1<e^H<3^H$，可取整数阈值 $N=3^H$。这个界远超实际穷举范围。[定理源码](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L22-L29) · [阈值定义](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Statement.lean#L27-L49)

以上是主问题的书面推导。系数积计算针对双 3-full 变体。

## 题目与定义

正整数 $m$ 称为 **3-full**，是指对每个素数 $p\mid m$，都有 $p^3\mid m$。例如 $432=2^4\cdot3^3$ 满足条件，$72=2^3\cdot3^2$ 中的指数 2 使它不满足条件。1 按空素因数分解满足条件。

埃尔德什第 366 题的主条目询问前项为 2-full、后项为 3-full 的相邻整数。本仓库研究两项均为 3-full 的变体。由于相邻整数互素，它也等价于问：是否有 $n(n+1)$ 的每个素因子指数都至少为 3？[题目来源](https://www.erdosproblems.com/366) · [双 3-full 变体题面](https://lefttosolve.com/p/Erdos366.erdos_366.variants.weaker)

## 条件性有限性

设 $n,n+1$ 均为 3-full，记 $R=\operatorname{rad}(n(n+1))$，即所有不同素因子的乘积。由于 $R^3\mid n(n+1)$，有 $R^3\le n(n+1)<(n+1)^2$。对 $(1,n,n+1)$ 应用 abc 猜想并取 $\varepsilon=1/4$，存在与 $n$ 无关的整数 $K\ge1$，使得

$$
n+1\le K R^{5/4}<K(n+1)^{5/6}.
$$

所以 $n+1<K^6$，可以取 $N=K^6+1$。标准 abc 猜想没有在此给出 $K$ 的数值，阈值以下可能有例外。[一页中文简述（PDF）](EventualThreeFull-brief-zh.pdf) · [Lean 源码](EventualThreeFull.lean)

## 2026-12-13 更新：外部有效 abc 结果给出的显式上界

OpenAI 发布的 [有效 abc Lean 定理](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L19-L24) `log_radical_bound` 给出了显式高度阈值。Andrew Sutherland 的 [独立核验记录](https://math.mit.edu/~drew/abc/#effectiveabc) 列出了该定理的表述比对和完整证明导出的内核检查。下面是将这个外部结果应用于本仓库题目的直接推论；它不是本仓库对 abc 的证明，也没有加入现有 Lean 4.19.0 文件的依赖。

设 $n,n+1$ 均为 3-full，$R=\operatorname{rad}(n(n+1))$，则 $R^3\le n(n+1)<(n+1)^2$，从而 $\log R<\tfrac23\log(n+1)$。若 $\log(n+1)\ge H:=\operatorname{heightThreshold}(1/3)$，将外部定理应用于互素三元组 $(1,n,n+1)$ 并取 $\eta=1/3$，得到相反的严格不等式 $\tfrac23\log(n+1)<\log R$。因此每组候选都满足

$$
\log(n+1)< H,\qquad n+1<e^H<3^H.
$$

按外部定理中常数的定义，$H=2^{\,2^{\,3\cdot 2^{9\,600\,000}}}$。这个界是显式的，但远不能用于实际穷举；它也不推出下文的统一常数 $K=100$。单靠本节的有效 abc 界，仍不能排除全部连续 3-full 整数对。

## 邻数中指数恰为 1 的素因子

设 $m$ 是 3-full，$t=m\pm1>0$，$H=\max(m,t)$。令 $S(t)$ 为恰好以一次幂整除 $t$ 的素数之积，空积为 1。逐素数比较得 $\operatorname{rad}(t)^2\le tS(t)$ 和 $\operatorname{rad}(m)^3\le m$，故 $r=\operatorname{rad}(mt)$ 满足 $r^6\le H^5 S(t)^3$。对 $1+\min(m,t)=H$ 取 abc 参数 $\varepsilon=1/11$，得到 $H^{11}\le K_{1/11}^{11}r^{12}$。两式给出 $H\le K_{1/11}^{11}S(t)^6$。因此当 $m$ 充分大时，两个邻数各有一个指数恰为 1 的素因子。附件核验的是从上述两个整数不等式到最后一个界的代数步骤。[Lean 算术引理](NeighborEstimate.lean)

## 系数积不超过 10000 的无条件计算

把相邻两项分别写为 $Ax^3,By^3$，其中 $A,B$ 均无立方因子且互素。若这两项都是 3-full，还必须有 $\operatorname{rad}(A)\mid x$、$\operatorname{rad}(B)\mid y$。交换两项后可令 $A\le B$。

早期脚本对每个 $2\le AB\le1024$ 的候选系数对，用 PARI/GP 的认证模式 `thueinit(...,1)` 求 $U^3-A^2B V^3=A^2$ 的全部整数解。此范围内 $A^2 B$ 不是立方，所用三次多项式不可约。保留 $A\mid U$、$UV>0$ 的解，令 $x=|U/A|$、$y=|V|$。正、负两个同号象限分别覆盖原方程 $Ax^3-By^3=\pm1$ 的两种符号。最后检查两项的根基整除条件。$AB=1$ 单独排除，因为两个正立方数不能相邻。[计算脚本](verify-thue.gp) · [PARI/GP 手册](https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html#thueinit)

| $AB$ 上界 | 无序系数对 | 还原的正整数解 | 两项均为 3-full |
|---:|---:|---:|---:|
| 1024 | 2135 | 97 | 0 |

这里限制的是 $AB$；对 $n$ 或 $x,y$ 没有设置搜索上限。

新版脚本对 $2\le AB\le10000$ 的 26,148 组无序系数先检查模 7 的立方剩余。若 $p\mid A$，则 $p\mid x$，故 $By^3\equiv\pm1\pmod{p^3}$。对 $p\equiv1\pmod3$ 检查 $B$ 是否为模 $p$ 的立方，对 $p=3$ 检查 $B\equiv\pm1\pmod9$，并交换两侧重复检查。筛后完整求解 12,609 个 Thue 方程，还原出 234 组正整数解，同时满足两条根基整除条件的有 **0 组**。此计算独立于 abc。

## 再用一次显式界限制系数积

令 $c=n+1$，$D=nc/R^3=AB(xy/R)^3\ge AB$。记 $H_j=2^{2^{3\cdot 2^{50j}}}$，$q=191999$，$T=3^{H_{q+1}}$，$U=3^{H_q}$。上文给出 $c<T$。当 $c\ge U$ 时，取 $\eta=64000/q$ 得 $c^{127999}<R^q$，故

$$
D^q<c^{2q}/R^{3q}<c<T.
$$

当 $c<U$ 时，由 $H_{q+1}\ge H_q^2$ 和 $H_q\ge 2q$ 得 $D^q<U^{2q}\le T$。两种情形均推出 $(AB)^q<T$。本仓库的 Lean 文件将两次外部估计的整数形式作为前提，验证阈值比较和后续推导。[上游定理](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L22-L29) · [阈值定义](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Statement.lean#L27-L49)

## 尚待证明的充分条件

若对所有正整数有 $c\le 100R^{3/2}$，则 $AB\le D\le 10000n/c<10000$，与计算矛盾。这个统一常数仍待证明。

## 复核命令

以下三个独立文件使用 Lean 4.19.0 标准库，PARI/GP 使用 2.17.2。在仓库根目录运行：

```sh
lean EventualThreeFull.lean
lean NeighborEstimate.lean
lean -DwarningAsError=true EffectiveThreeFull.lean
gp -fs 50000000 -q verify-thue.gp </dev/null
gp -q -f -s 128000000 verify-3full-10000.gp </dev/null
```

前三条应以状态码 0 退出。主定理为 `ConsecutiveThreeFull.no_consecutive_three_full_eventually`，以 `ABC` 为显式前提。两次计算的预期结果分别为 `[1024, 2135, 97, 0]` 和 `[10000, 26148, 12609, 234, 0]`。
