# 39ed 的中心化 Gram 与公因子

固定目标 $n$ 和素因子 $a\ge5$。写 $\Gamma_n(q)=\mathbf 1_{\mathrm{Chen}(q)}\mathbf 1_{\mathrm{Chen}(n-q)}$，$\beta(b)=\log(a)\Lambda(b)\Gamma_n(ab-8)$。把 $q+8=ab$ 与 $q+6=dm$ 接合后，$d$ 行取

\[
v_d^0(b)=\mathbf1_{b\in I_d}
\left(\mathbf1_{b\equiv r_d\ (d)}-\frac{\mathbf1_{(b,d)=1}}{\varphi(d)}\right),
\qquad r_d=2\bar a\pmod d .
\]

$I_d$ 是由乘积窗、$b\ge a$ 和互补因子窗切出的整数区间。$T$ 是有限模数族，其中 $(d,6a)=1$，$\eta_d$ 是实带符号权，原长权取 $\eta_d=c(d)=-\mu(d)\log d$。以下估计中心残差 $\sum_b\beta(b)\sum_{d\in T}\eta_dv_d^0(b)$。被减去的单位主项仍须与真实 $\beta$ 配对。[原 Type-II 展开](Chen39MarkedTypeII.md)

## 完整周期与导子分解

写 $g=(d,e)$、$\ell=[d,e]$。两个剩余类在模 $g$ 相容，且都是单位。展开两个 $v^0$ 的乘积，完整周期的四个归一化密度依次为 $1/\ell$、$1/(\ell\varphi(g))$、$1/(\ell\varphi(g))$、$1/(\ell\varphi(g))$。两个混合密度用单位剩余类到模 $g$ 的等纤维投影，最后一个密度用 $\varphi(d)\varphi(e)=\varphi(\ell)\varphi(g)$。所以

\[
\sum_b v_d^0(b)v_e^0(b)
= \frac{|I_d\cap I_e|}{\ell}\left(1-\frac1{\varphi(g)}\right)+O(1)
= |I_d\cap I_e|\frac{g-g/\varphi(g)}{de}+O(1).
\]

误差在所有奇模上均匀。双同余的取整误差至多 1，两个混合项经单位条件容斥后误差至多为 $\tau(e)/\varphi(e)$ 和 $\tau(d)/\varphi(d)$，最后一项至多为 $\tau(\ell)/(\varphi(d)\varphi(e))$。用奇数 $u$ 上 $\tau(u)\le\varphi(u)$ 即得常数界。

以整数的完整周期为测度，若改写为分母 $\varphi(d)\varphi(e)$，还要保留乘子 $\varphi(\ell)/\ell$。直接用分母 $de$ 可以把准确的 Gram 写成平方和。设

\[
H(k)=\varphi(k)-\frac{\mu(k)^2}{\varphi(k)},\quad
C_k(b)=\sum_{\substack{d\in T,\ k\mid d\\b\in I_d}}\frac{\eta_d}{d}.
\]

对 $k\ge1$，$0\le H(k)\le\varphi(k)\le k$，且 $H(1)=0$。由 $\sum_{k\mid g}\varphi(k)=g$ 和
$\sum_{k\mid g}\mu(k)^2/\varphi(k)=\prod_{p\mid g}(1+1/(p-1))=g/\varphi(g)$，得到 $g-g/\varphi(g)=\sum_{k\mid g}H(k)$。按 $k$ 重排便有

\[
G:=\sum_b\left|\sum_{d\in T}\eta_dv_d^0(b)\right|^2
=G_{\rm main}+O\!\left(\Big(\sum_{d\in T}|\eta_d|\Big)^2\right),
\qquad G_{\rm main}=\sum_b\sum_{k>1}H(k)|C_k(b)|^2 .
\]

复权公式也成立，此时 Gram 的第二行取共轭。对于实权，Lean 的 `centeredMean_as_gcd_kernel` 核对完整周期均值的代数改写，`sum_gramWeight` 和 `gramWeight_nonneg` 给出系数恒等式和非负性，`mainGram_eq` 给出任意有限正模数族的全双和等式。逐个 $b$ 应用于当前覆盖它的行，即得上述主项。[Lean 核验](Chen39CenteredGram.lean)

两组模数的交叉主项相应为 $\sum_{b,k>1}H(k)C_{1,k}(b)\overline{C_{2,k}(b)}$。若所有跨组对的公因子都是 $g_0$，且各行共用同一 $I$，交叉主项简化为 $|I|(g_0-g_0/\varphi(g_0))(\sum_{d\in T_1}\eta_d/d)\overline{(\sum_{e\in T_2}\eta_e/e)}$。若其中一组的归一化带符号和为零，剩余为取整误差。

## 聚合稀疏模数与对角下界

令 $T\subset(R,2R]$、$K=|T|$，且所有 $I_d$ 的长度至多 $B$。记 $N_k=\#\{d\in T:k\mid d\}$。对每个 $b$ 用 Cauchy 再换和，得到

\[
G_{\rm main}
\le\sum_{d\in T}\frac{|\eta_d|^2|I_d|}{d^2}
        \sum_{\substack{k\mid d\\ k>1}}H(k)N_k
\le2R\sum_{d\in T}\frac{\tau(d)|\eta_d|^2|I_d|}{d^2}.
\]

第二步用 $H(k)\le k$ 和 $N_k\le\lfloor2R/k\rfloor$，Lean 的 `mainGram_shell_upper` 核对了固定一个活跃模数族的版本。这对同尺度子块的并集一次成立，涵盖重复公因子。用 $\tau(d)=d^{o(1)}$ 及真实 $c(d)$ 的大小，有 $G\ll B(K/R)R^{o(1)}+K^2\log^2(2R)$。中心残差上界为 $\|\beta\|_2(\sqrt{BK/R}\,R^{o(1)}+K\log(2R))$。当 $B\asymp X/a$、$\|\beta\|_2\ll \log(a)\sqrt{B\log(2B)}$ 时，$K/R$ 和 $K/\sqrt B$ 若各有固定幂次节省，聚合残差就有幂次节省。此处可原样使用真实的两枚 Chen 掩码。

同一二倍区间中的任何 $d\in T$ 只整除自己，故 $k=d$ 的导子层无法被其他行抵消。Lean 的 `mainGram_shell_lower` 给出

\[
G_{\rm main}\ge \sum_{d\in T}\frac{H(d)}{d^2}|\eta_d|^2|I_d|.
\]

更具体地，$k>R$ 的层严格等于右侧，余下非负主量来自 $2\le k\le R$。这由 Lean 的 `mainGram_shell_split` 给出。若从原双和减去 $d=e$ 的全部项，每个较小 $k$ 仍须减去自己的各行自平方，所得交叉部分可以有两种符号。对互异的 $d,e$，若两者都与 6 互素，则共享的 $k$ 还满足 $k\le 2R/7$。由于 $d/k,e/k$ 都是大于 1 的模 6 单位，且互不相等，其中至少一个不小于 7。

当 $\varphi(d)\ge2$ 时 $H(d)\ge3\varphi(d)/4$。对完整壳 $T=\{R<d\le2R:(d,6a)=1,\ d\text{ 平方自由}\}$，一致有

\[
\sum_{d\in T}\frac{\varphi(d)}d\ge \frac{R}{10}-O(\sqrt R+\log(2R)).
\]

从两条模 6 单位类得 $R/3+O(1)$ 个，删去 $a$ 的倍数和各 $p^2$ 的倍数，损失至多 $(R/3)(1/a+\sum_{p\ge5}p^{-2})+O(\sqrt R)$。用 $\varphi(d)/d\ge1-\sum_{p\mid d}1/p$，并在两条单位类上求和，损失再增加至多 $(R/3)\sum_{p\ge5}p^{-2}+O(\log(2R))$。代入 $1/a\le1/5$ 和 $\sum_{p\ge5}p^{-2}\le1/4$ 即得所示常数。

若这些行的区间均长 $\gg B$，$|\eta_d|=\log d$ 使主 Gram 至少为 $\gg B\log^2 R$。例如公共长窗中 $B/R^2\to\infty$ 时，取整误差也低于此主量。整个正比例模数族的 Gram 和 $\|\beta\|_2$ 所给的 Cauchy 包络因而没有幂次收益。实际加权残差仍可受 $\beta$ 与行的相关性影响。

## 真实权的导子投影与带符号小导子

另可用字符正交展开尚未对 $b$ 取平方的中心行。对 $k\mid d$，模 $d$ 上由模 $k$ 原始字符诱导的字符等于 $\chi_k(b)\mathbf1_{(b,d)=1}$。$r_d$ 是单位，且模 $k$ 化为 $r_k$。模 $k$ 的原始字符数 $M(k)=(\mu*\varphi)(k)$ 由模 $g$ 的全部 $\varphi(g)$ 个字符按导子分组后反演得到。Lean 的 `sum_nonprincipal` 和 `primitiveCount_nonneg` 对应这个系数。因此实际中心残差等于

\[
\sum_{k>1}\sum_{\chi_k\ {\rm primitive}}
\overline{\chi_k(r_k)}\sum_b\beta(b)\chi_k(b)C^\times_k(b),\qquad
C^\times_k(b)=\sum_{\substack{d\in T,\ k\mid d\\b\in I_d,\ (b,d)=1}}
\frac{c(d)}{\varphi(d)}.
\]

若各 $I_d$ 共用 $I$，并只取 $b>2R$ 的真素数，则 $C^\times_k(b)=\sum_{d\in T:k\mid d}c(d)/\varphi(d)$ 在 $I$ 内为常数。一个明确的额外充分条件是对真实 $\beta$ 有

\[
\sum_{k\le2R,\ k>1}\sum_{\chi_k\ {\rm primitive}}
\left|\sum_{b\in I}\beta(b)\chi_k(b)\right|^2
\ll B^2X^{-2\epsilon}.
\]

此时对原始字符用 Cauchy，另用 $M(k)\le k$ 和 $N_k\le\lfloor2R/k\rfloor$，得 $\sum_k M(k)|C^\times_k|^2\le2R\sum_d\tau(d)|c(d)|^2/\varphi(d)^2=R^{o(1)}$，因此中心残差至多 $BX^{-\epsilon}R^{o(1)}$。普通乘法大筛的右边 $(B+O(R^2))\|\beta\|_2^2$ 在 $B\gg R^2$ 时仍可达 $B^2$ 乘对数。对于依 $d$ 改变的 $I_d$，$C^\times_k(b)$ 须保留在 $b$ 的内和。

固定有限导子可由带符号前缀和控制，同时保留变化的 $I_d$。这里取完整模数壳 $R<d\le2R$、$(d,6a)=1$，以及一个互补因子窗 $H<m\le2H$。固定 $b$ 后，$b\in I_d$ 只把 $d$ 进一步截在 $[(ab-2)/(2H),(ab-2)/H)$，或由独立于 $d$ 的窗条件把整项置零。若 $\Lambda(b)\ne0$，写 $b=s^j$，则 $(b,d)=1$ 只再排除素数 $s$。对固定平方自由导子 $k$，若 $(k,6as)>1$，系数为零。其余情形按 $d=kt$ 拆开得

\[
C^\times_k(b)=-\frac{\mu(k)}{\varphi(k)}
\left(\log k\,\Delta U_{6ask}-\Delta A_{6ask}\right).
\]

记 $U_L(Y)=\sum_{t\le Y,(t,L)=1}\mu(t)/\varphi(t)$、$A_L(Y)=\sum_{t\le Y,(t,L)=1}c(t)/\varphi(t)$，$\Delta$ 是将 $d$ 的当前截段除以 $k$ 后取两个前缀的差。整数开闭端点按相应前缀取整。从 $U_6\to0$、$A_6$ 有限收敛起步，先删去 $k$ 的固定素因子。每再删一个素数 $p\ge5$，$U$ 的差为 $O(1/p)$，$A$ 的差为 $O((1+\log p)/p)$，均对前缀上端点一致。常数来自删素递推的比率 $1/(p-1)\le1/4$。将有限小 $p$ 和大 $p$ 分开，有限次重复即得前缀收敛对至多两枚追加素因子 $a,s$ 一致。有效截段的两端都至少是 $R/k-O(1)$，故 $\sup_{a,b}|C^\times_k(b)|=o(1)$，固定有限导子的真实带掩码贡献为 $o(\|\beta\|_1)$。这里使用完整壳的带符号前缀，任意移除 $d$ 时需要对应的带符号和。[前缀极限与删素递推](Chen39SignedLongDivisors.md)

整数 Gram 的 $C_k(b)$ 也可用带符号前缀控制。设 $V_L(Y)$、$A^d_L(Y)$ 分别是 $U_L(Y)$、$A_L(Y)$ 将分母改成 $t$ 的版本。对于 $6\mid L$，令 $g_L$ 可乘，在 $p\nmid L$ 时 $g_L(p^j)=1/[p(p-1)^j]$，在 $p\mid L$ 时为零。比较素数处的生成函数 $(1-z/p)/(1-z/(p-1))$ 可得

\[
V_L(Y)=\sum_{s\le Y}g_L(s)U_L(Y/s),\qquad
A^d_L(Y)=\sum_{s\le Y} g_L(s)\bigl(A_L(Y/s)-(\log s)U_L(Y/s)\bigr).
\]

$0\le g_L\le g_6$，且 $\sum_s g_6(s)(1+\log s)<\infty$。素数处的非平凡质量为 $1/[p(p-2)]$，其对数矩为 $(p-1)\log p/[p(p-2)^2]$，两者对 $p\ge5$ 可和。因此截去卷积尾巴后，现有 $U_L\to0$、$A_L$ 的有限极限给 $V_L\to0$、$A^d_L$ 的有限极限，在固定 $6k$ 上删去可变素数 $a$ 的一致性得到保留。对固定 $k$，完整模数壳上有

\[
C_k(b)=-\frac{\mu(k)}{k}\left(\log k\,\Delta V_{6ak}-\Delta A^d_{6ak}\right)=o(1),
\]

对 $b,a$ 一致。若所有 $I_d$ 落入同一个长度 $B$ 的区间，固定有限导子对整数 $G_{\rm main}$ 只贡献 $o(B)$。大导子的末层仍有上一节的下界。

仍需对增长导子证明保留真实 $\beta$ 的投影界或直接符号抵消。长项 $m=1$ 在 $ab-2>D$ 为真素数时只由 $d=ab-2$ 贡献，给出 $\log(ab-2)\log(a)\Lambda(b)\Gamma_n(ab-8)$。这一贡献和中心的真实加权主量仍需估计。

## Lean 复验

```powershell
Set-Location 'goldbach-two-sol-1130/lean'
$source = 'goldbach-chen-39ed/normal-sol'
$env:LEAN_NUM_THREADS = '1'
& $lake env lean '-DautoImplicit=false' '-DwarningAsError=true' "--root=$source" "$source/Chen39CenteredGram.lean"
```
