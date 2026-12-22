# 不存在连续两个均为 3-full 的正整数

**Yinuo Xiang · 预印本与 Lean 4 工程**  
*No Two Consecutive Positive Integers Are 3-Full*

称正整数 m 为 3-full，如果每个整除 m 的素数 p 都满足 p³ ∣ m。依此定义，1 也是 3-full。

英文稿在下列两篇预印本的指定结果成立的前提下，论证对每个正整数 n，乘积 n(n+1) 都有一个指数为 1 或 2 的素因子。由相邻数互素，这等价于连续两个正整数不能同时为 3-full。范围是 Erdős 第 366 题的双 3-full 弱变体。混合的 2-full、3-full 问题仍未由本稿解决。

## 贡献声明

Yinuo Xiang 选择了研究变体和目标，提出检验预印本方法的适用性，并要求检查证明缺口和形式化。在作者指导下，OpenAI 的 ChatGPT 和 Codex 完成了本文大部分数学推导，撰写了项目专用 Lean 证明和复算程序，执行了编译与计算，并起草了论文。五类技术工作均有 AI 实质参与（5/5）。这个计数只表示任务覆盖面，无法据此推定智力贡献比例。英文论文末尾与中文说明第 3 页给出了具体分工和待复核事项。

本版保留[最初公开的版本](https://github.com/xiangyinuo4-droid/consecutive-3-full/tree/d369f0eefff6d4eb76ceafa69bf0dab6a6c80fe5/Cubefull)的数学推导、Lean 源码、程序与审计记录。本次修订调整了标题与主定理表述，补充署名和 AI 贡献声明。

## 阅读顺序

1. [中文审阅说明](paper/guide-zh.pdf) 用三页介绍命题、证明路线、形式化边界和贡献分工。
2. [英文稿](paper/cubefull.pdf) 第 3 节和附录 B 说明如何从预印本得到所用的逐点估计。第 4、5 节推导局部贡献，第 6 节将大数估计与有限验证衔接。附录 A 给出常数复核方法。
3. 先读 [Lean 主定理](lean/Twelve/WithNative.lean) 与 [前提的定义](lean/Twelve/Average.lean)，再对照 [逐点测试](lean/Twelve/Pointwise.lean)、[审计输出](lean/audit.txt) 和 [构建记录](lean/build.log)。
4. [独立复算](checks) 含有理区间运算、符号恒等式及两种整数生成方法。两份列表逐项相同，在 1 到 2⁵⁴ 的闭区间内共有 1,156,359 个 3-full 数，最小间距为 3。程序没有向此界以外扩大搜索。

## 已经核验的命题

在 Twelve.Paper 命名空间中，主定理的类型为

```lean
theorem no_pair (P : PointwiseInput) :
    ¬ ∃ n : ℕ, 0 < n ∧ CubeFull n ∧ CubeFull (n+1)
```

PointwiseInput 是本文定义的数学前提，包含局部模型的存在性、局部测试不等式和逐点谱高度上界。英文稿给出从外部结果到这个前提的纸面推导。尚未在 Lean 中构造该前提的证明项，也未形式化两篇预印本的基础理论。审阅时应将定理类型和公理列表放在一起读。

有限验证用 native_decide 计算至 2⁵⁴，额外信任 Lean 编译器和运行环境。仅依赖常规内核公理的 reduction_pointwise 明列有限证书和逐点前提。较小区间 n+1 ≤ 2¹⁸ 另有纯内核计算。详见 [Lean 工程说明](lean/README.md)。

## 复现

以下命令均从解压后的 Cubefull 目录执行。可先用 `sha256sum -c SHA256SUMS` 校验文件。

**Lean 4.19.0** 需要 elan、Git，以及首次下载依赖所需的网络或已有缓存。mathlib 的版本固定于清单文件。

```sh
(
  cd lean
  lake exe cache get
  bash verify.sh
)
```

**独立复算** 需要 Python 3、SymPy、g++ 和 Bash。脚本在临时目录编译并将输出与随附文本逐行比较。

```sh
bash checks/verify.sh
```

**排版** 需要 TeX Live 的 amsart、Latin Modern、XeLaTeX，以及 Noto Serif CJK SC 和 Noto Sans CJK SC 字体。英文稿与中文说明均附独立源文件。

```sh
(
  cd paper
  pdflatex -halt-on-error cubefull.tex
  pdflatex -halt-on-error cubefull.tex
  xelatex -halt-on-error guide-zh.tex
  xelatex -halt-on-error guide-zh.tex
)
```

## 稿件状态与文献版本

本稿供独立审阅。投稿前请核对外部输入与附录 B 的对应关系、作者署名、贡献归属、文献优先权及期刊的披露要求。以下校验值对应所引 PDF，压缩包未附预印本全文。

- [S · Absolute spectral height inequalities on the projective line](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)
  - 定理 3.3 第 (3.8) 式，第 2 节的度量、局部权重和高度记号。
  - Git blob `45f394bf58f3f027c66693ba81d364f7a7e49c59`
  - SHA-256 `ceb103a5340739235684658f612f1eeebae88ffa1ba492c72710cf0fd58598b1`
- [B · Beal’s conjecture and primes of order three](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf)
  - 使用第 3 节的坐标及度量，第 (4.2)–(4.4)、(4.9) 式，引理 4.1、4.2(ii)、5.2、6.3，第 (6.1)–(6.2) 式。本文所用十二次有理函数、根的平均高度及分素数讨论均在本稿内推导。
  - Git blob `4ac22917c6350102009d13c0cfc752031cce68da`
  - SHA-256 `3f090021c5c0f91171a41263b1286b29cba1c7c12d13b3a15ac820b7330389fe`
