# 39ed 的一侧筛模型与真右端

设 \(N=\lfloor3X/5\rfloor\)，\(I_N=(N,2N]\cap\mathbf Z\)，\(Q_N=\{q\in I_N:q\text{ 和 }q+6\text{ 都是陈素数}\}\)。目标保持在 \(W_X=[X+\lfloor X/2\rfloor+1,2X]\cap\{n\equiv4\pmod6\}\)。陈素数判据为 \(p\) 素且 \(\Omega(p+2)\le2\)，按重数计。

## 原窗五个模 30 分支的无条件下界

`Chen39NextPositive.right_window_all_mod_thirty_hits_log_two` 给出统一的 \(c>0\) 和 \(X_0\)。每个 \(s\in\{4,10,16,22,28\}\) 都可先固定一个右端 \(q\)，使所有 \(X\ge X_0\) 时，\(W_X\) 中至少 \(cX/(1+\log(3X+1))^2\) 个不同的 \(n\equiv s\pmod{30}\) 有真表示 \(n=(n-q)+q\)。`right_window_all_mod_thirty_counts_log_two` 给出只计目标的结论。具体右端如下。

| \(n\bmod30\) | 采用的 \(p\bmod30\) | 固定 \(q\) |
|---|---|---|
| 4 | 11 | 23 |
| 10 | 17 | 23 |
| 16 | 11 | 5 |
| 22 | 11 | 11 |
| 28 | 11 | 17 |

用尺度 \(X\) 的已经校准的普通两陈素数卷积，逐一取 \(T\equiv22\pmod{30}\) 和 \(T\equiv4\pmod{30}\) 的线性多个 \(T>3X\)。真实陈权模 5 只取 \(\{1,2,4\}\)，所以两左权只能分别同在余数 1 或 2。两端皆至多 \(2X\)，所以每个有权对至少一个落在原右窗。加总并用单端权和 \(\ll X/(1+\log(3X+1))\)、单点权 \(\le\log(3X)\)，得到两个真左素数余数类各有二对数尺度的不同素数。再逐个平移到真目标，保留窗口下界，因上界排除至多 \(q\le23\) 个整数。四个固定右端的因子条件直接核验，其中 \(25=5\cdot5\) 按重数计为两个素因子。

## 可直接使用的 Lean 结果

对 `ChenZeroTransfer` 的已验左筛权，保持其模型值 \(S(n)=((m-v)1_{I_N})*1_{Q_N}(n)\) 与 Fourier 误差上界 \(N^{1-\kappa}\)。`Chen39ZeroBoundary.failures_le_adaptive_low_add_power` 将原来的固定阈值换成

\[
H_{N,\kappa,\sigma}=N^{(1-2\kappa+\sigma)/2}\sqrt{\max(1,|Q_N|)},\qquad 0<\sigma<1.
\]

原窗所有无真表示的目标数至多 \(\#\{n\in W_X:S(n)<H\}+X^{1-\sigma}\)。取 \(\sigma=\kappa\) 时，\(H\le N^{1-\kappa/2}\)。证明直接保留 Parseval 右端的精确 \(\ell^2\) 质量 \(|Q_N|\)。若高模型值出现在真失败点，它的平方由误差卷积付出。`frozen_of_adaptive_model_estimate` 把所需低值估计接到冻结命题的异常集上界。

原固定阈值的低值前提，若成立，就迫使每个充分大的实尺度块中至少有 \(N^{1-5\kappa/8}/2\ge N^{27/32}/2\) 个真的提升右端（`model_forces_lifted_count`）。取一枚 \(n\equiv16\pmod{30}\) 的高模型值目标，同时避开 \(4X^{1-\kappa}\) 个可能的高误差目标。此处真卷积至少为固定阈值的一半，单个真左权至多 \(N^{\kappa/8}\)。在该同余类每个有贡献的真右端都使一组三素数成立。两种情形为

\[
\begin{array}{c|c|c}
q & \text{三个素数} & \text{另一平移的要求}\\
30a+17 & 30a+17,\ 30a+23,\ 6a+5 & \Omega(30a+19)\le2\\
30a+23 & 30a+23,\ 30a+29,\ 6a+5 & \Omega(30a+31)\le2.
\end{array}
\]

原筛权若满足 \(\nu(p)\ne0\Rightarrow p\not\equiv0,3\pmod5\)，则 \(q=30a+23\) 会使 \(p=n-q\equiv3\pmod5\)，该项为零。`genuine_pair_eq_branch17_sum` 给出逐目标的真卷积等式，`rough_model_forces_branch17_count` 将上述数目完全放在 \(q\equiv17\pmod{30}\)。这些是模型低值前提的必要条件。

`adaptive_model_forces_lifted_count` 给出自适应低值前提的必要条件。此时模型阈值减半仍由真卷积达到。若有贡献的提升端点总数为 \(L\)，则 \(L\le|Q_N|\) 和 \(L N^{\kappa/8}\ge H/2\) 给出 \(L\ge N^{1-9\kappa/4+\sigma}/4\ge N^{7/16+\sigma}/4\)。每个充分大的实尺度校准块均满足该式。

## 一点分布与普通二元卷积的信息边界

以下有限命题不需要任何素数分布猜想。给定整数 \(N\ge2\) 和任意实权 \(0\le a(q)\le W\) 支撑在 \(I_N\)，存在权 \(b\) 使 \(b(q)\in\{0,4a(q)\}\) 且 \(b(q)b(q+6)=0\) 对每个整数 \(q\) 成立，同时满足下列估计。

- 对任意子区间 \(J\subseteq I_N\)、模数 \(1\le d\le N\)、余数 \(r\) 及 \(\theta\in\mathbf R\)，记 \(A=\{q\in J:q\equiv r\pmod d\}\)。则 \(\left|\sum_{q\in A}(b(q)-a(q))e^{2\pi i q\theta}\right|\le60W\sqrt{|A|\log(2N)}\)。特别地，模数 \(d\le D\le N\) 的最坏绝对误差之和至多 \(120\sqrt2 W\sqrt{ND\log(2N)}\)，也允许每个模数单独选 \(J,r,\theta\)。
- 每个整数 \(T\) 的有序普通卷积误差满足 \(\left|(b*b)(T)-(a*a)(T)\right|\le261W^2\sqrt{N\log(2N)}\)。

**证明。** 对 \(I_N\cup(I_N+6)\) 中的每个下标 \(q\) 独立取公平位 \(\xi_q\)，在 \(I_N\) 上令 \(b(q)=4a(q)\xi_q(1-\xi_{q+6})\)，外部取零。有 \(\mathbf E b(q)=a(q)\)，而 \(b(q)b(q+6)\) 含因子 \((1-\xi_{q+6})\xi_{q+6}\)。只需考虑 \(W>0\) 及非空 \(A\)。

固定 \(A,\theta\)，改一位至多改变两个加权项，实部或虚部至多改变 \(8W\)。至多 \(2|A|\) 位相关。McDiarmid 的有界差分不等式和实虚两部分的并界给出 \(\Pr(|F|\ge t)\le4\exp(-t^2/(128W^2|A|))\)，其中 \(F\) 为第一条的指数和。取 \(t=48W\sqrt{|A|\log(2N)}\)。所有 \(J,d,r\) 组合至多 \(N^4\) 个，圆周上取 \(N^3\) 个等距频率，并界至多 \(4N^7(2N)^{-18}\)。导数绝对值至多 \(12\pi WN|A|\)，所以移到最近格点的误差至多 \(6\pi W|A|/N^2\le3\pi W\)，给出常数 60。模数总误差再用 \(|A|\le2N/d\) 及 \(\sum_{d\le D}d^{-1/2}\le2\sqrt D\)。[McDiarmid 的原始论文](https://doi.org/10.1017/CBO9781107359949.008)

固定 \(T\)。当 \(p+q=T\) 且 \(|p-q|\notin\{0,6\}\) 时，两组用到的位相离，故 \(\mathbf E(b(p)b(q))=a(p)a(q)\)。对角至多一项，期望变为 \(4a(p)^2\)。间隔六至多两项，变为零。均值误差至多 \(5W^2\)。改一位至多影响两个位置，每个位置至多在两个有序项出现。四项各至多变化 \(16W^2\)，总变化至多 \(64W^2\)。至多 \(2N\) 位相关，故卷积偏离均值至少 \(t\) 的概率至多 \(2\exp(-t^2/(4096NW^4))\)。取 \(t=256W^2\sqrt{N\log(2N)}\)，同时控制至多 \(4N+1\) 个目标的失败概率至多 \(2(4N+1)(2N)^{-16}\)。两类失败概率之和小于 1，因而存在同一组选位满足两条估计。均值误差并入常数 261。

这个构造也适用于支撑本来就在真实陈素数上的权。抽稀权保留单点真性，并在上述精度内复现普通二元卷积和每个单点 Fourier／进程检验。它的间隔六相关却恒为零。因此，仅这些检验无法迫使某个已证左筛权的支撑带有任何间隔六。真实全集的右端点由同时成立的两个陈素数谓词定义，因而需要直接涉及该相关性的输入。

Grimmelt–Teräväinen 定理 1.1 控制两个独立陈端点的和。Bienvenu–Shao–Teräväinen 对陈素数的定理 1.1 要求仿射系统有限复杂度，而 \(q\) 与 \(q+6\) 的线性部分相同。Bin Chen 的小间隔定理以待选定的有界间隔和允许多个因子的平移为结论。核对这些定理的量词后，本轮未得到真右端点的低值幂次界。[Grimmelt–Teräväinen 定理 1.1](https://arxiv.org/pdf/2508.16400#page=2)、[Bienvenu–Shao–Teräväinen 定理 1.1](https://arxiv.org/pdf/2106.09001#page=2)、[Bin Chen 定理 1.2 与第 4 节](https://arxiv.org/pdf/2402.00748)
