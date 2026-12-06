# 39ed 真坏集上的交换与对偶测试

记 \(W_s(X)=\{X+\lfloor X/2\rfloor<n\le2X:n\equiv s\pmod {30}\}\)，\(s=4,16\)。写 \(C(p)=1_{\mathrm{Chen}(p)}\)，\(R(a)\) 表示 \(a,a+6\) 都是真陈素数。令 \(B\subset W_s(X)\) 由冻结题的真失败目标组成，测试 \(t(n)\) 在 \(B\) 外延拓为零。以下左端始终用 \(C\)，包括 \(p=3\) 及所有小素数行。右端可用固定五坐标 \(q=5b-8\)，也可取任意实权 \(f(q)\)。在固定五坐标保留模 30 及 \(b\bmod5\) 信息时，物理步长可取 \(M=150\)。[冻结题面](../../public/statement.txt)

## 交换消失与剩下的对偶方向

若 \(q,r\) 都是硬陈且 \(R(q)\) 或 \(R(r)\)，则 \(q+r\notin B\)。因为取另一枚为左端立即给出冻结题的真实见证。于是限制到 \(B\) 后，实际交换核 \(t(q+r)1_{q+r\in B}\) 中含真右端的行、列逐项为零。若测试 \(t\ge0\) 且右权在所有非真右端上 \(f\le0\)，剩下的每对权积 \(f(q)f(r)\ge0\)。故坏集交换二次型非负，乘任意逐对非负的硬远位移或三角补权也成立。这个符号适用于真右权减非负参考的误差。[坏集交换的消项和非负方向](Chen39BadTargetDual.lean)

对原对偶测试，定义

\[
D_t(q)=\sum_{p=0}^{2X}t(p+q)C(p)
      =\sum_{n\in B}t(n)1_{n\ge q}C(n-q).
\]

有 \(D_t(a)=0\) 对每个真锚 \(a\) 成立。因而任意带符号右权只有 \(R(q)\) 为假的一部分进入 \(\sum f(q)D_t(q)\)。若 \(t\ge0\)，则 \(D_t(q)\ge0\)，给出按该部分的正负权分开的准确方向。余下的测试量来自真实左端与非真右端的配对，仍需估计。

还可对任意有限真锚集 \(A\) 精确缩小每个右行的测试集合。\(D_t(q)\) 只需在 \(\{n\in B:n\ge q,\ n-q+a\notin B\text{ 对所有 }a\in A\}\) 上求和。若某个锚移位仍在 \(B\)，该行的真左因子必为零。单锚 \(a\) 时，这就是从 \(B\) 扣掉与平移 \(B+(q-a)\) 的重叠。此式对任意支持在 \(B\) 上的测试成立，包括任意有符号测试。[逐右行的锚移位消项](Chen39BadTargetDual.lean)

## 真锚附近的有限变差界与坏块界

对任意 \(M\)，写

\[
\mathrm{TV}_M(t)=\sum_{n=0}^{2X}|t(n+M)-t(n)|.
\]

对任意 \(q\)，用同一 \(p\) 配对，得到 \(|D_t(q+M)-D_t(q)|\le\mathrm{TV}_M(t)\)。若每个带权右端 \(q\) 都和某枚真锚 \(a\) 相差至多 \(H\) 个 \(M\)-步，则

\[
\left|\sum_q f(q)D_t(q)\right|
\le H\,\mathrm{TV}_M(t)\sum_q|f(q)|.
\]

体现在原窗下尾上，若每个 \(n\in B\) 的权响应 \(\sum_{q\le n}f(q)C(n-q)\le-\tau\)，则
\(\tau|B|\le H\,\mathrm{TV}_M(1_B)\sum_q|f(q)|\)。该界对任意实 \(f\) 和真坏集测试成立，不需要右权零均值。[对偶重排、分步和一侧界](Chen39BadTargetDual.lean)

还有无幅度假设的情形。若真坏集 \(B\) 是 \(J\) 个步长 \(M\) 的完整有限等差段的并集，则任何段的 \(H\) 步深内部都有权响应等于零。事实上，若该处 \(n\) 对某个 \(q\) 有真左端 \(p=n-q\)，则 \(p+a=n+(a-q)\) 仍在同一坏段，并由 \(a\) 给真见证。故若 \(B\) 上逐目标响应非零，例如严格为负，每段至多 \(2H\) 个格点，得到

\[
|B|\le2HJ .
\]

对 \(H\le X^\eta\)、\(J\le X^\rho\) 且 \(\eta+\rho<1\)，这是保留真坏集和全部左端的幂次上界。如果所有 \(q\) 都在各自锚的右侧，则只需左边界，纸面常数可降为 \(HJ\)。在步长 \(150\) 上，这一区域保留固定五的修正模槽。没有从坏集定义推出 \(J\) 小，也没有证明增长的 \(Q\) 可由近真锚覆盖。[完整坏块的内部消项与计数](Chen39BadTargetDual.lean)

## 固定有限锚的算术限制

选 \(q_0=4547\)。它是硬陈，\(q_0+8=5\cdot911\) 且 \(911\) 素，\(q_0+2=4549\) 素。它和真锚 \(47\) 都在模 150 余 47 的槽，差 \(4500\)。\(q_0+6=29\cdot157\)，最小素因子为 29。这个固定例子保留 \(w\le28\) 的粗糙筛行。

对任意固定有限真锚集 \(A\)，在每个目标类 \(4,16\) 可另造一段真陈左端测试。给每个 \(a\in A\) 选一个不同的大素数 \(\ell_a\)，要求 \(p\equiv a-q_0\pmod{\ell_a}\)。由于 \(a\ne q_0\) 且 \(a\ne q_0-2=4545\)，可令 \(\ell_a\) 避开 \(a-q_0,a-q_0+2\) 的素因子。同余使 \(p(p+2)\) 可容许，同时 \(p+q_0-a\) 是大于 \(\ell_a\) 的倍数。再令 \(p\equiv17\) 或 \(29\pmod{30}\)，CRT 给一条固定可容许级数。在左端的无条件真陈级数下界上平移 \(q_0\)，原冻结窗上边界只损失常数个点。因此对每个充分大的 \(X\)，有至少 \(c_A X/\log^2X\) 个目标在该类内满足 \(C(n-q_0)=1\)，且所有被选 \(a\) 的 \(n-a\) 都不是素数。

这些目标满足固定有限锚排除条件。它们可能通过别的真右端表示，故对实际全坏集仍只使用上两节的精确消项、低变差界和整段上界。[固定右标记与一般 CRT 构造](Chen39BadTargetDual.lean) [真陈级数下界](../fast-sol/ChenFixedRightEndpoint.lean#L72)

同一限制还适用于一批缓慢增长的锚，以下为纸面推论。设 \(A_X\) 中的真锚至多为 \((\log X)^D\)，且 \(|A_X|=o(\log X/\log\log X)\)。可从 \(((\log X)^{D+2},2(\log X)^{D+2}]\) 给各锚选不同素数。这个区间的素数供给由 Chebyshev \(\vartheta(x)\sim x\) 保证。CRT 模数于是为 \(X^{o(1)}\)。使用对 \(d\le X^\theta\) 一致的已证真陈级数下界 \(cX/(d^2\,\mathrm{scaleLog}(X)^2)\)，平移后仍保留 \(X^{1-o(1)}\) 个真左目标。由全真右端的四根上界，对任意固定 \(\epsilon>0\)，可让 \(A_X\) 包含全部 \(a\le(\log X)(\log\log X)^{3-\epsilon}\) 的真锚。[一致级数下界](../ChenRightWindowLogTwo.lean#L2038) [全真右端四根界](Chen39FourRootUpper.lean#L605) Chebyshev 渐近

## 复核

```powershell
Set-Location 'goldbach-two-sol-1130/lean'
$source = 'goldbach-chen-39ed/normal-sol'
$audit = 'tools/audit39public'
$main = Join-Path (Get-Location) '.lake/build/lib/lean'
$base = & "$bin/lake.exe" env (Get-Command pwsh).Source -NoProfile -Command '$env:LEAN_PATH'
$env:LEAN_PATH = "$main;$source/.sparse-dynamic-build;$source/.d32e2e-audit-build;$audit/finitefamily;$audit;goldbach-chen-39ed/fast-sol/.build;$base"
$env:LEAN_NUM_THREADS = '1'
& "$bin/lean.exe" '-DautoImplicit=false' '-DwarningAsError=true' "--root=$source" "$source/Chen39BadTargetDual.lean"
```
