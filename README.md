# 连续 3-full 整数与 abc 猜想

**假设 abc 猜想成立，则存在正整数 $N$，使对每个 $n\ge N$，$n$ 与 $n+1$ 至少有一项不是 3-full。** 本仓库给出这一已知条件性结论的 Lean 4 形式化，以及一次针对小系数的无条件 Thue 方程计算。所有正整数中是否存在一组连续 3-full 数，仍是开放问题。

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

$
\log(n+1)< H,\qquad n+1<e^H<3^H.
$

按外部定理中常数的定义，$H=2^{\,2^{\,3\cdot 2^{9\,600\,000}}}$。这个界是显式的，但远不能用于实际穷举；它也不推出下文的统一常数 $K=32$。**连续 3-full 整数对的存在性仍未解决。**

## 邻数中指数恰为 1 的素因子

设 $m$ 是 3-full，$t=m\pm1>0$，$H=\max(m,t)$。令 $S(t)$ 为恰好以一次幂整除 $t$ 的素数之积，空积为 1。逐素数比较得 $\operatorname{rad}(t)^2\le tS(t)$ 和 $\operatorname{rad}(m)^3\le m$，故 $r=\operatorname{rad}(mt)$ 满足 $r^6\le H^5 S(t)^3$。对 $1+\min(m,t)=H$ 取 abc 参数 $\varepsilon=1/11$，得到 $H^{11}\le K_{1/11}^{11}r^{12}$。两式给出 $H\le K_{1/11}^{11}S(t)^6$。因此当 $m$ 充分大时，两个邻数各有一个指数恰为 1 的素因子。附件核验的是从上述两个整数不等式到最后一个界的代数步骤。[Lean 算术引理](NeighborEstimate.lean)

## 系数积不超过 1024 的无条件计算

把相邻两项分别写为 $Ax^3,By^3$，其中 $A,B$ 均无立方因子且互素。若这两项都是 3-full，还必须有 $\operatorname{rad}(A)\mid x$、$\operatorname{rad}(B)\mid y$。交换两项后可令 $A\le B$。

脚本对每个 $2\le AB\le1024$ 的候选系数对，用 PARI/GP 的认证模式 `thueinit(...,1)` 求 $U^3-A^2B V^3=A^2$ 的全部整数解。此范围内 $A^2 B$ 不是立方，所用三次多项式不可约。保留 $A\mid U$、$UV>0$ 的解，令 $x=|U/A|$、$y=|V|$。正、负两个同号象限分别覆盖原方程 $Ax^3-By^3=\pm1$ 的两种符号。最后检查两项的根基整除条件。$AB=1$ 单独排除，因为两个正立方数不能相邻。[计算脚本](verify-thue.gp) · [PARI/GP 手册](https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html#thueinit)

| $AB$ 上界 | 无序系数对 | 还原的正整数解 | 两项均为 3-full |
|---:|---:|---:|---:|
| 1024 | 2135 | 97 | 0 |

这里限制的是 $AB$；对 $n$ 或 $x,y$ 没有设置搜索上限。

## 常数 32 的作用

若两项均为 3-full，则 $R\mid xy$，所以 $D=n(n+1)/R^3=AB(xy/R)^3\ge AB$。假如有适用于每个正整数 $n$ 的显式界 $n+1\le K R^{3/2}$，平方整理得 $AB\le D\le K^2n/(n+1)<K^2$。因而 **若能证明统一常数 $K=32$ 有效**，就可结合上面的计算排除所有反例。标准 abc 猜想在 $\varepsilon=1/2$ 时仅保证某个统一常数存在；本仓库没有证明 $K=32$。文件中取 $\varepsilon=1/4$、$1/11$ 和 $1/2$ 对应的常数各自独立。

## 复核命令

Lean 4.19.0 只需标准库，PARI/GP 使用 2.17.2。在仓库根目录运行：

```sh
lean EventualThreeFull.lean
lean NeighborEstimate.lean
gp -fs 50000000 -q verify-thue.gp </dev/null
```

前两条应以状态码 0 退出。主定理为 `ConsecutiveThreeFull.no_consecutive_three_full_eventually`，以 `ABC` 为显式前提。最后一条应输出 `[1024, 2135, 97, 0]`。
