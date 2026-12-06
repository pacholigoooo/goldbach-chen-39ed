# 39ed 的整窗远位移二次矩

固定五支路取真素数 \(b\) 且 \(q+8=5b\)。右端还必须有硬条件 \(\mathrm{Chen}(q)\)，可乘任意实带符号权 \(f(q)\)。例如 \(f\) 可取原长 Möbius 核，或只取其 \(m=1\) 行。大于 3 的两枚加数在原模 6 目标中都余 5。固定五支路于是有 \(q\equiv17\bmod30\)，而 \(n\equiv4,16\bmod30\) 时左端 \(p=n-q\) 分别余 17、29。右端集合记为 \(Q\)。以下 \(W\) 是冻结窗口 \([X+\lfloor X/2\rfloor+1,2X]\) 限制到其中一个目标类。[原整窗二次矩及近位移扣除](39ed-子块聚合与整窗下尾.md#L82)

## 两枚真陈左端的共同筛

令 \(K(q,r)=\#\{n\in W:n\ge q,r,\ \mathrm{Chen}(n-q),\ \mathrm{Chen}(n-r)\}\)。设 \(q\le r\)、\(h=r-q\) 及 \(x=n-r\)，两枚左端是 \(x,x+h\)。先付掉 \(x\le w^2\) 的至多 \(w^2+1\) 个目标。对余项，\(x+2,x+h+2\) 各自至多有一枚不超过 \(w\) 的素因子，若无则记标签 1。将两标签记为 \(u,v\)。固定五支路的自配对中，两左端模 30 都余 17 或都余 29。因此

\[
u,v\in\mathcal T_w=\{1\}\cup\{p:7\le p\le w,\ p\text{ 素}\}.
\]

同一标签行满足 \(u\mid x+2,\ v\mid x+h+2\)。有解必须 \((u,v)\mid h\)，若相容则模 \(D=[30,[u,v]]=30[u,v]\) 落在一个类上。原 \(n\) 窗平移后仍是区间。在 \(D\) 的商坐标上筛四个仿射根 \(0,-2,-h,-h-2\)，略去 \(p\le5\) 及 \(p\mid D\)。Lean 核验逐行上界

\[
4\bigl(\lfloor B/D\rfloor-\lfloor A/D\rfloor+1\bigr)
   \prod_{\substack{p\le w,\ p\text{ 素}\\p\nmid D}}(1-\nu_p(h)/p)
   +w^{2080},
\]

其中 \([A,B]\) 是左端 \(x\) 的区间，且在所略过的 \(p\le5\) 可取 \(\nu_p=0\)。`clean_targets_row_card_eq` 将实际固定类目标的每一行逐一对应到这个左端区间，`row_empty_of_incompatible` 给出 CRT 不相容时的零项。[行界与窗口对应的 Lean 核验](Chen39FarWindowMoment.lean)

令 \(V_4(h;w)=\prod_{7\le p\le w}(1-\nu_p(h)/p)\)，并令 \(M_w=\sum_{u\in\mathcal T_w}1/u\)。每条标签行仅需略掉至多两枚 \(p\ge7\)，因此密度损失至多 \((7/3)^2\)。还有精确的标签倒数质量

\[
\sum_{\substack{u,v\in\mathcal T_w\\(u,v)\mid h}}\frac1{30[u,v]}
=\frac1{30}\left(M_w^2-\sum_{\substack{7\le p\le w\\p\text{ 素}}}\frac1{p^2}
+\sum_{\substack{7\le p\le w\\p\text{ 素},\,p\mid h}}\frac1p\right).
\]

记 \(N_{qr}\) 为剔除 \(n<\max(q,r)\) 后的整段目标区间长度，模 30 限制由行模承担。对每个相容标签行，商长至多 \(N_{qr}/D+2\)。舍入、短左端和行数相加后，

\[
K(q,r)\ll (N_{qr}/30)M_w^2 V_4(h;w)+w^{2082}.
\]

这个界逐对保留了两枚左端的共同筛密度。\(w=\lfloor X^{1/20000}\rfloor\) 时，最后一项为 \(O(X^{2082/20000})\)。

## 远位移上的密度矩

若 \(h>2\)，对 \(p\ge7\) 有

\[
\nu_p(h)=4-2\mathbf1_{p\mid h}-\mathbf1_{p\mid h-2}-\mathbf1_{p\mid h+2}.
\]

三个可碰撞条件在同一素数上互斥。以 \(V_4^0(w)=\prod_{7\le p\le w}(1-4/p)\) 为基线，碰撞 \(p\mid h\) 的修正是 \(1+2/(p-4)\)，另外两种是 \(1+1/(p-4)\)。用有限素数乘积界，并将收敛的 \(\prod_p(1+O(p^{-2}))\) 吸收入常数，得到

\[
V_4(h;w)\ll \frac{\mathfrak s(h)}{\log^4(w+1)},\qquad
\mathfrak s(h)=\left(\frac h{\varphi(h)}\right)^2
       \frac{h-2}{\varphi(h-2)}\frac{h+2}{\varphi(h+2)} .
\]

任意固定 \(j\ge1\) 均有 \(\sum_{3\le h\le 2X}\mathfrak s(h)^j\ll_j X\)。事实上，\((t/\varphi(t))^m=\sum_{d\mid t}a_m(d)\)，其中 \(a_m\) 是非负平方自由支撑可乘函数，\(a_m(p)=(1-1/p)^{-m}-1=O_m(1/p)\)。对 \(t\le 2X+2\) 换和后用 \(\sum_d a_m(d)/d<\infty\)。在 \(h,h-2,h+2\) 三个因子上用 Hölder 即得所述界。这里无需对每个 \(h\) 以最大 \(\log\log X\) 损失替代共同密度。[本地素数乘积与倒数和接口](../../tools/Chen39ThirdNecessary.lean#L11)

令 \(F_{>Y}=\sum_{q,r\in Q,\ |q-r|>Y} f(q)f(r)K(q,r)\)。把 \(f\) 延拓为零，记 \(R_f(h)=\sum_q|f(q)f(q+h)|\)，则 \(\|R_f\|_1\le\|f\|_1^2\) 且 \(\|R_f\|_\infty\le\|f\|_2^2\)。对任意固定 \(j>1\) 及 \(Y\ge2\)，

\[
|F_{>Y}|\ll_j
\frac{X M_w^2}{\log^4(w+1)}
 (X\|f\|_2^2)^{1/j}\|f\|_1^{\,2-2/j}
+w^{2082}\|f\|_1^2 .
\]

这仍是绝对值上界。以真实 \(f\) 的固定五支路为例，右端硬掩码可再用 \(q,q+2,q+8\) 三根，模 30 固定，并只需一个小标签。对 \(q>w^2\) 三根在每个 \(p\ge7\) 都不同，所付小行和舍入至多 \(O(w^{2081}+w^2)\)。因此 \(\#\operatorname{supp} f\ll XM_w/\log^3 X\)，比例依然是对数级。取 \(w=\lfloor X^{1/20000}\rfloor\) 并用完整长核的 \(\|f\|_2^2\ll X\log^5 X\)，上式例如给 \(O_j(X^3 M_w^{3-1/j}/\log^{2-3/j} X)\) 加上一项有幂次节省的舍入。若 \(f\) 只取 \(|c(q+6)|\le\log(2X+6)\) 的顶行，可进一步得到 \(O_j(X^3 M_w^{4-1/j}/\log^{8-3/j}X)\) 加舍入。冻结题需要用 \(X^{1-\delta}\) 控制失败数，所以这些对数收益还需一个保留符号的远项估计。[长核二范数](Chen39MarkedTypeII.md)

## 真交换目标与跨支路

每对硬陈右端 \(q,r\) 在 \(q+r\in W\) 时有一个确定的共同目标 \(n=q+r\)，因为两枚左端交换成 \(r,q\)。因此

\[
K(q,r)=\mathbf1_{q+r\in W}
+\#\{n\in W:n\ne q+r,\ n\ge q,r,\ \mathrm{Chen}(n-q),\ \mathrm{Chen}(n-r)\}.
\]

交换项可以原样乘 \(f(q)f(r)\)。特别地，若这个权积为负，保留下界 \(K(q,r)\ge\mathbf1_{q+r\in W}\) 给出真负项。固定五支路的自配对只在 \(n\equiv4\bmod30\) 有这种交换。若 \(Q\subset(3X/4,X]\) 且 \(q\equiv17\bmod30\)，所有 \(q+r\) 都在相应冻结窗口，包括取整后的左端点。这个支路的确切远交换二次型为

\[
\operatorname{Swap}_{>Y}(f)
= \left(\sum_{q\in Q}f(q)\right)^2
   -\sum_{\substack{q,r\in Q\\|q-r|\le Y}} f(q)f(r).
\]

近项的绝对值至多 \((2Y+1)\|f\|_2^2\)。若 \(\sum f=0\) 且 \(Y=0\)，纯非对角交换便严格等于 \(-\|f\|_2^2\)。对 \(n\equiv16\bmod30\)，整个同支交换项为零。原权的全局零均值仍需输入。任意右窗的总交换项至多 \(\|f\|_1^2\)，对原 \(\|f\|_2^2\) 上界是 \(X^2\) 乘对数。[交换、冻结窗口和零均值特例的 Lean 核验](Chen39FarWindowMoment.lean)

使用三角近系数 \(a_Y(h)=(1-|h|/(Y+1))_+\) 时，交换远型在 \(\sum f=0\) 下对任意 \(Y\) 都非正。因为每对 \(q,r\) 同时落在 \((Y+1-|q-r|)_+\) 个滑窗 \(q,r\in[t-Y,t]\) 内，所以近型为

\[
\frac1{Y+1}\sum_t\left(\sum_{\substack{q\in Q\\q\le t\le q+Y}}f(q)\right)^2 .
\]

它非负，且至多 \((Y+1)\|f\|_2^2\)，因为每窗至多 \(Y+1\) 个坐标，每个坐标恰出现 \(Y+1\) 次。取 \(1-a_Y\) 得补交换型。它恰为总交换 \((\sum f)^2\) 减上述近型。

当右端是真 \(q,q+6\) 素数且大于 5 时，右端模 30 余数只在 \(11,17,23\)。它们的所有交换对为

| 右端类 | 目标类 |
| --- | --- |
| \(11+11\) | \(22\) |
| \(11+17\) | \(28\) |
| \(11+23\)，\(17+17\) | \(4\) |
| \(17+23\) | \(10\) |
| \(23+23\) | \(16\) |

另在 \(n\equiv16\) 中，\(q\equiv17,23\) 的左端分别余 \(29,23\)。后者的 \(p+2\) 强制标签 5，\(q\equiv11\) 则只有 \(p=5\) 的边缘项。因此 \(17\times23\) 的 \(h\equiv\pm6\bmod30\) 跨项只需一个 \(M_w\)，\(23\times23\) 无 \(M_w\) 因子。\(n\equiv4\) 时，\(q\equiv11,17,23\) 分别给左端 \(23,17,11\)。此时 \(11\times23\) 的混合项同样只有一个 \(M_w\)，且 \(h\equiv\pm12\bmod30\) 的真实交换仍在。若给某支路的 \(f\) 含有 \(q+6\) 非素时的右端余数，则上表只适用于表内三类，行界仍可用于其余标签。

令 \(f_+=\max(f,0)\)、\(f_-=\max(-f,0)\)，记 \(F_{\sigma\tau}=\sum_{|q-r|>Y} f_\sigma(q)f_\tau(r)K(q,r)\)。保符号的精确缺口是

\[
F_{>Y}=F_{++}+F_{--}-2F_{+-}.
\]

共同筛上界可代入两个同号项。异号项需要实重叠的下界。若目标低尾的容忍量为 \(t\asymp X/\log^A X\)，除开已支付近端及模型下尾，远端需 \(2F_{+-}\ge F_{++}+F_{--}-O(X^{3-\delta}/\log^{2A}X)\)。目前有上面可精确扣除的交换项，尚缺余下真陈左相关与右端符号联动的估计。

## 复验

```powershell
Set-Location 'goldbach-two-sol-1130/lean'
$source = 'goldbach-chen-39ed/normal-sol'
$audit = 'tools/audit39public'
$main = Join-Path (Get-Location) '.lake/build/lib/lean'
$base = & "$bin/lake.exe" env (Get-Command pwsh).Source -NoProfile -Command '$env:LEAN_PATH'
$env:LEAN_PATH = "$main;$source/.sparse-dynamic-build;$source/.d32e2e-audit-build;$audit/finitefamily;$audit;goldbach-chen-39ed/fast-sol/.build;$base"
$env:LEAN_NUM_THREADS = '1'
& "$bin/lean.exe" '-DautoImplicit=false' '-DwarningAsError=true' "--root=$source" "$source/Chen39FarWindowMoment.lean"
```
