# 平均位移与固定间隔 6

对端点谓词 $S$，记 $E_h(X)$ 为 39ed 原窗 $[X+\lfloor X/2\rfloor+1,2X]$ 中模 6 余 4 且找不到 $p,q,q+h\in S$、$p+q=n$ 的目标数。取真实陈素数谓词与 $h=6$ 时，这就是冻结失败数，两枚右端点和左端点均保留加二移位的素因子重数限制。[冻结题面](../../public/statement.txt) · [Lean 声明](Chen39ShiftSlices.lean)

## 平均估计何时足够

若 $6\in H_X$、$|H_X|\le D X^\alpha$，且 $\sum_{h\in H_X} E_h(X)\le C|H_X|X^{1-\eta}$ 对每个充分大的整数 $X$ 成立，其中 $0\le\alpha<\eta<1$，则 $E_6(X)\le CD X^{1-(\eta-\alpha)}$。这是用非负性从总和取出固定项。它允许只在包含 6 的固定同余类中平均，决定能否取出固定项的是该移位族的实际大小。比如移位族只有固定次对数幂大小时，任意幂次节省都足够。当前工作没有证明真实陈素数在这种窄族上的平均估计。[Lean 充分归约](Chen39ShiftSlices.lean)

## 一个同时通过所有可见剩余类的反例

存在同一个无穷集合 $S\subseteq\{6a+5:a\ge0\}$，在每个目标都缺少间隔 6 表示。然而对任意固定 $A>0$ 和 $0\le\gamma<1$，所有充分大的整数 $k$ 都有如下性质。对每个 $2\le\ell\le k^A$，每个 $1\le d\le k^\gamma$ 和每个 $r<d$，存在 $0\le a\le k$ 且 $a\equiv r\pmod d$，使

\[
n=6k+10=p+q,\qquad p=6(k-a)+5,\quad q=6a+5,\quad p,q,q+6\ell\in S.
\]

同一性质也适用于 $\ell=0$。因此即使先用有限模数限制三个端点，只要该模数内有可容许的见证余数，其他这些位移仍然有见证。也可以只挑 $\ell\equiv1\pmod d$ 的较大移位，固定项 $\ell=1$ 依然全部失败。[真实共享见证量词与比特条件的 Lean 等价](Chen39ShiftSlices.lean)

取独立比特 $\xi_j$，令 $\Pr(\xi_j=1)=[4(1+\log(j+2))^2]^{-1}$。令 $6a+5\in S$ 当且仅当 $(\xi_a,\xi_{a+1})=(1,0)$。相邻索引不能同时入选，直接排除间隔 6。在固定 $(k,\ell,d,r)$ 下，候选 $a$ 从 $[0,k]\cap(r+d\mathbb Z)$ 选取。三个长度为二的索引块从 $a,a+\ell,k-a$ 开始。对 $\ell\ge2$，前两块不相交，第三块与任一块相交只可能在 $|k-2a|\le1$ 或 $|k-2a-\ell|\le1$ 时发生，合计至多删六个 $a$。当 $\ell=0$，合并前两块即可。

每个索引在六个形如 $\pm a+c$ 的位置中，各对应至多一个候选 $a$。因此贪心选一个候选，至多剔除 36 个与它共享比特的候选。可以选出 $\gg k^{1-\gamma}$ 个互不重叠的见证机会。因为索引至多 $k+k^A+1$，每个比特取 0 的概率至少 $3/4$，取 1 的概率均为 $\gg_A(1+\log k)^{-2}$。每个机会的成功概率至少 $c_A(1+\log k)^{-6}$，且选出后的各机会相互独立。固定 $(k,\ell,d,r)$ 无见证的概率因此至多

\[
\exp\!\left(-c_{A,\gamma}\,\frac{k^{1-\gamma}}{(1+\log k)^6}\right).
\]

每个 $k$ 至多需对 $O(k^{A+2\gamma}+1)$ 个 $(\ell,d,r)$ 并集。总失败概率对 $k$ 可求和，所以几乎每个样本只有有限多个坏 $k$。再对整数 $A$ 和有理 $\gamma<1$ 取可数交，得到对每对固定实数参数都适用的单一集合。

同一个集合还可在每条固定的索引等差数列上有 $\asymp_d N/\log^2 N$ 个不超过 $N$ 的入选索引。上界由取 1 的独立比特数控制，期望为 $O_d(N/\log^2 N)$，方差不超过期望。下界在 $[N/2,N]$ 中取该数列中较多的一个奇偶类。所选长度为二的块互不重叠，入选数的期望为 $\gg_d N/\log^2 N$，方差同样不超过期望。切比雪夫不等式在 $N=2^j$ 上给出可求和的尾概率，再用前缀计数的单调性推广至所有 $N$。固定数列之间也只需取可数交。

例如 $H_X$ 取任意多项式范围内、包含 6 的非负 6 的倍数。对上述反例和充分大的 $X$，有 $\sum_{h\in H_X}E_h(X)=E_6(X)=X/12+O(1)$。若 $|H_X|\asymp X^\alpha$，移位平均就达到 $X^{1-\alpha}$，而间隔 6 的失败数仍为线性量级。这表明仅靠移位平均时，$\eta>\alpha$ 的阈值不能改成 $\eta\ge\alpha$。对尺度再平均也保留这个固定坏截面。

有限复验使用 SHAKE256 展开的一个确定性比特样本。在 $k=16384,\ldots,20479$ 上，4096 个目标在间隔 6 全部失败，间隔 0 及 $12,18,\ldots,384$ 的 262144 个目标与位移对全部成功。同时指定右端索引的模 $d\le8$ 任一余数，9437184 个检查格仍全部成功。这里有限样本使用均匀型比特，稀疏无穷集合由上面的概率证明给出。[可复验脚本](check_shift_slice_counterexample.mjs)

```powershell
node 'goldbach-chen-39ed/normal-sol/check_shift_slice_counterexample.mjs'
```

## 真陈素数的仿射压缩

交换两组表示可将 $(n,h)$ 换成 $(n+h,-h)$，同一枚左端点 $p$ 和三个陈条件都保留。若要继续用同一个仿射映射 $T(x)=Ax+B$ 从原证据继承加二移位，需有 $T(x+2)=T(x)+2$，于是 $A=1$。同时要求 $T(x+h)=T(x)+6$ 就强制 $h=6$。例如，按 $h=6k$ 取斜率 $1/k$ 时，原有的 $+2$ 公式变成距离 $2/k$ 的公式。[偏移量恒等式](Chen39ShiftSlices.lean)

即使放弃继承加二移位，整数压缩也不能统一保留普通陈数的素性。固定 $k\ge2$、可容许输入类 $q=kt+r$，即 $\gcd(r(r+2),k)=1$，以及任意整数平移常数 $b$。存在任意大的真陈素数 $q\equiv5\pmod6$，使压缩后的 $t+b$ 为合数。取充分大的素数 $L>k,|r-kb|,|r+2-kb|$，在原类中加上 $t\equiv-b\pmod L$。模 $L$ 下 $q,q+2$ 分别同余 $r-kb,r+2-kb$。它们非零，若某个整数等于零就会使 $k$ 整除 $r$ 或 $r+2$，违反可容许性。所构造的是一个固定的可容许模 $kL$ 类。已有普通陈数等差下界供应任意大的输入，而 $L\mid t+b$ 且 $t+b>L$。Lean 同时验证自然数和整数偏移。这个结论只用普通陈数，若另有关于两枚右端点的联合分布，还要单独核对它能否支持映射。[真陈数压缩反例](Chen39AffineCompression.lean) · [所用等差数列下界](../fast-sol/ChenSeventeenProgressions.lean)

一组真实见证是 $p=23,q=47,h=66$，给 $70=23+47$ 和 $136=23+113$。三个加二移位分别为 $25=5^2,49=7^2,115=5\cdot23$。压缩 $x\mapsto(x-3)/11$ 把两个右端点送到 $4,10$。同时，三枚受保证的素数与三项加二移位的全部素因子合起来为 $\{5,7,23,47,113\}$，其中没有任何一对相差 6。因此这组证据连直接重用已知素数及其因数的方式也不能构造间隔 6 的一对。[有限真陈素数见证](Chen39ShiftSlices.lean)

## Lean 复验

两份源码用 Lean 4.36.0、锁定 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 严格编译。这里复用 `ChenSeventeenProgressions` 和 `ChenAdmissibleResidueLift` 的已编译模块。`Chen39ShiftSlices.lean` 保留官网原式作为核验目标，并按成员关系核对失败集后验证它与归约输出等价。

```powershell
Set-Location 'goldbach-two-sol-1130/lean'
$source = 'goldbach-chen-39ed/normal-sol'
$env:LEAN_NUM_THREADS = '1'
$base = & "$bin/lake.exe" env (Get-Command pwsh).Source -NoProfile -Command '$env:LEAN_PATH'
if ($LASTEXITCODE -ne 0) { throw 'Lean project import path is unavailable' }
$env:LEAN_PATH = 'tools/audit39public;' + $base
foreach ($module in @('Chen39ShiftSlices', 'Chen39AffineCompression')) {
    & "$bin/lean.exe" '-DautoImplicit=false' '-DwarningAsError=true' "--root=$source" "$source/$module.lean"
    if ($LASTEXITCODE -ne 0) { throw "Lean failed for $module" }
}
```
