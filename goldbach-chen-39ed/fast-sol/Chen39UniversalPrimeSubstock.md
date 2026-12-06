# 固定真素数子集与原窗整行无表示

取固定 \(0<\gamma\le 1/2\)，令 \(w(r)=(\log(3+r))^\gamma\)。每枚素数 \(\ell>11\) 用同一个整数 \(b_\ell=\lfloor\sqrt\ell\rfloor\)。从全体素数定义唯一的集合 \(\mathbb P^\#\)。素数 \(r\) 入集，当且仅当满足以下至少一个条件。

- 存在素数 \(11<\ell\le w(r)\)，使 \(r\equiv b_\ell\bmod\ell\)。
- 存在两枚不同素数 \(11<\ell_1,\ell_2\le w(r)\)，使 \(r\equiv b_{\ell_i}+2\bmod\ell_i\) 对两枚都成立。

另记 \(\mathbb P^\star\) 为第一条只取 \(\ell\equiv1\bmod6\)、第二条改为三枚不同素数的版本。两个集合的定义对一切尺度和一切待测形状同时有效。

## 固定仿射素数组的无条件删失界

设 \(\mathcal F=(f_i)_{i=1}^k\)，\(f_i(t)=a_it+c_i\) 为固定整数仿射式，\(a_i>0\)，完全相同的式子只数一次。两条不同的比例式至多同时取素数有限次。若 \(f_j/f_i=A/B\) 约为互素正整数之比，\(B>1\) 时 \(B\mid f_i(t)\)，\(B=1\) 时 \(A>1\) 且 \(f_j(t)=Af_i(t)\)。某个素模的旧根覆盖全部类时，真素点也至多有限个，因为至少一个 \(f_i(t)\) 必须等于该素数。下文可取 \(\mathcal F\) 可容，且各对不成比例。

写 \(\nu_{\mathcal F}(\ell)\) 为 \(\prod_i f_i\) 在 \(\mathbb Z/\ell\mathbb Z\) 的不同根数，定义

$$
Q_{\mathcal F}(d)=d\prod_{\ell\mid d}\bigl(1-\nu_{\mathcal F}(\ell)/\ell\bigr).
$$

对任意 \(\ell\mid d\)，若 \(b\bmod d\) 命中旧根，则该行真素点至多 \(k\) 个。可容行的自然尺度为 \(X/[(\log X)^k Q_{\mathcal F}(d)]\)。以下结论可用于任意 \(d\le X^\eta\)，其中 \(\eta<1\) 固定。

取充分大的固定 \(C_{\mathcal F}\)，比所有斜率、非零交叉行列式的素因子和 \(2(k+2)\) 大。对每个 \(i,j\)，\(f_i(-c_j/a_j)\) 是固定有理数 \(A/B\)。充分大 \(\ell\) 时，整数 \(A-Bb_\ell\) 与 \(A-B(b_\ell+2)\) 均非零且绝对值小于 \(\ell\)。放大 \(C_{\mathcal F}\) 后，可使所有 \(\ell>C_{\mathcal F}\) 上旧根数恰为 \(k\)，且对每个 \(i\) 额外排除的 \(f_i=b_\ell,b_\ell+2\) 两根互异并避开全部旧根。这一判断在 \(t=b+du\) 中对 \(\ell\nmid d\) 原样成立。

令 \(L=\log X\)，\(w_-=(L/3)^\gamma\)，并置

$$
J_d=\{\ell\text{ 素数}:\ C_{\mathcal F}<\ell\le w_-,\ \ell\nmid d\},\qquad
A_d=\sum_{\ell\in J_d}\ell^{-1},\qquad
A_{1,d}=\sum_{\substack{\ell\in J_d\\\ell\equiv1\ (6)}}\ell^{-1}.
$$

在 \(1\le t\le X,\ t\equiv b\bmod d\) 的真素元组中，至少一个 \(f_i(t)\notin\mathbb P^\#\) 的元组数满足

$$
\ll_{\mathcal F,\eta,\gamma}
\frac{X}{L^k Q_{\mathcal F}(d)}(1+A_d)e^{-2A_d}.
\tag{1}
$$

对 \(\mathbb P^\star\)，相应上界为

$$
\ll_{\mathcal F,\eta,\gamma}
\frac{X}{L^k Q_{\mathcal F}(d)}(1+A_d)^2e^{-A_d-A_{1,d}}.
\tag{2}
$$

### 标记行和上筛误差

先略去 \(t<\sqrt X\)，其计数 \(O(\sqrt X/d+1)\)。其余 \(f_i(t)\gg_{\mathcal F}\sqrt X\)，所以 \(w(f_i(t))\ge w_-\)。固定一个未入集的 \(f_i(t)\)。它在 \(J_d\) 上没有第一类标记，第二类标记的精确集合 \(S\subset J_d\) 大小至多 \(m\)，其中 \(\mathbb P^\#\) 取 \(m=1\)，\(\mathbb P^\star\) 取 \(m=2\)。

每个 \(S\) 给出模 \(d\prod_{\ell\in S}\ell\) 的一条 CRT 进程。在其余 \(J_d\) 上，排除 \(k+c_\ell\) 根，\(\mathbb P^\#\) 取 \(c_\ell=2\)，\(\mathbb P^\star\) 取 \(c_\ell=1+\mathbf1_{\ell\equiv1\ (6)}\)。对不在 \(J_d\) 的素数只排除旧根。筛到 \(s=X^\kappa\)，其中 \(\kappa>0\) 足够小且固定。标记行的模因子及 \(\ell\le C_{\mathcal F}\) 可以全略。对大端 \(t\) 而言真素值全大于 \(s\)，故这些限制确为真素点的必要条件。

所需上筛可用分块 Bonferroni 给出。把筛素数分到 \((s^{2^{-j-1}},s^{2^{-j}}]\)，最后一块截去 \(\ell\le C_{\mathcal F}\)。对每块展开到偶数阶 \(2(j+B)\)，\(B\) 为固定正整数。对每个 \(t\)，局部截断和非负且上界该块无命中的指示函数。独立局部模型中，各块的 \(\sum_\ell\nu(\ell)/\ell\) 有统一上界 \(B_0\)，因为每个素模最多 \(k+2\) 根且素数倒数和满足 Mertens 估计；各块的无命中局部积也有统一正下界。阶 \(2(j+B)+1\) 的余项至多 \(B_0^{2(j+B)+1}/(2(j+B)+1)!\)，故乘起所有截断只给局部积一个有界因子。这个常数同时适用于各 \(d,S\)。

展开中每个平方自由模数 \(e\) 的系数绝对值至多 1，且

$$
e\le s^K,\qquad K=\sum_{j\ge0}2^{-j}2(j+B)<\infty.
$$

每个 \(e\) 与标记行模数互素。给定各根后 CRT 计数在预期长度外误差至多 1，所有根的总误差至多 \(\prod_{\ell\mid e}\nu(\ell)\le e\)。每行误差因此为 \(O(s^{2K})\)。选 \(0<\kappa<\min(1/2,(1-\eta)/(4K))\)，至多 \(O((1+w_-)^m)\) 个 \(S\) 的误差以及 \(t<\sqrt X\) 的计数均可吸收进 (1) 或 (2)；例如除以自然尺度后，二者有幂次节约，而 \(A_d,A_{1,d}=O(\log\log(3w_-))\)。这里用到的素数估计可参见 [Rosser–Schoenfeld 的素数函数和 Mertens 估计](https://doi.org/10.1215/ijm/1255631807)。

### 归一到旧根后求和

旧根 Euler 积上界为 \(O_{\mathcal F,\kappa}(L^{-k}\prod_{\ell\mid d}(1-\nu_{\mathcal F}(\ell)/\ell)^{-1})\)。对未标记 \(\ell\in J_d\) 加额外根后，相对旧根的因子为 \(1-c_\ell/(\ell-k)\)。标记 \(\ell\in S\) 付 \(1/\ell\)，也去掉原来的 \(k\) 根及额外根因子。故重插全部未标记模型因子后，单行上界为

$$
O_{\mathcal F,\eta,\gamma}\left(
\frac{X}{L^k Q_{\mathcal F}(d)}
\prod_{\ell\in J_d}\Bigl(1-\frac{c_\ell}{\ell-k}\Bigr)
\prod_{\ell\in S}\frac1{\ell-k-c_\ell}
+s^{2K}
\right).
$$

对 \(|S|\le m\) 求和至多再乘 \(O_{\mathcal F}((1+A_d)^m)\)，因为 \(\sum_{\ell\in J_d}1/(\ell-k-c_\ell)=A_d+O_{\mathcal F}(1)\)。两个产品分别至多 \(e^{-2A_d}\) 和 \(e^{-A_d-A_{1,d}}\)。再对 \(i\le k\) 求和即得 (1) 和 (2)。

## 固定进程与增长进程的区别

对固定 \(d\)，Mertens 估计给 \(A_d=\log\log w_-+O_{\mathcal F,d}(1)\)，以及 \(A_{1,d}=\tfrac12\log\log w_-+O_{\mathcal F,d}(1)\)。所以 \(\mathbb P^\#\) 的相对自然尺度损失是 \(O((1+\log\tau)/\tau^2)\)，其中 \(\tau\asymp_\gamma\log w(2X)\)。\(\mathbb P^\star\) 是 \(O((1+\log\tau)^2/\tau^{3/2})\)。删失界本身无条件。若完整素数集满足任一固定形状、任一固定容许进程的 Hardy–Littlewood 渐近，用 \(\mathbb P^\#\) 或 \(\mathbb P^\star\) 要求每个 \(f_i(t)\) 入集后，仍有同一个主项和同一局部常数。对 \(1\le t\le X\) 的逐尺度上界也适用于固定比例端点截取。模 6 素数的估计见 [Williams 的算术级数 Mertens 定理](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)。

若 \(d\) 增长，(1) 中精确取 \(\tau_d=e^{A_d}\)。一个便于对 \(d\le D\le X^\eta\) 一致使用的量是

$$
\tau_*=\max\left(1,\frac{\log w_-}{1+\log\log(3D)}\right).
$$

把 \(\ell\mid d\) 分在 \(\log(3D)\) 两侧。较大者的倒数和由 \(\log D/[\log(3D)\log\log(3D)]\) 控住，较小者用全素数或 \(\ell\equiv1\bmod6\) 的 Mertens 估计。因此 \(A_d\ge\log\tau_*-O_{\mathcal F}(1)\)，\(A_{1,d}\ge\tfrac12\log\tau_*-O_{\mathcal F}(1)\)。(1) 和 (2) 的相对上界可分别换成 \(O((1+\log\tau_*)/\tau_*^2)\) 和 \(O((1+\log\tau_*)^2/\tau_*^{3/2})\)。特别是 \(\log\log(3D)=o(\log\log X)\) 时一致为 \(o(1)\)。这给的是自然尺度上的绝对误差。要在整个增长模数范围继承完整渐近，还需完整真素形状在该范围有相应主项和误差。若把所有早期标记素数放进 \(d\)，这些标记可能在整行被避开，固定模数的 \(\tau\) 不能直接用于这种行。

### 实素数上可见的增长模数边界

固定 \(0<\beta\le\gamma\)，取 \(z=L^\beta\)，\(d=\prod_{11<\ell\le z}\ell\)，\(U_0=w(X)\)。对单式 \(f(t)=t\)，每个充分大 \(X\) 至少有一条容许 \(b\bmod d\) 删掉 \(\gg (\beta/\gamma)^2 X/[L\varphi(d)]\) 个真素数。因此在 \(\log d\asymp L^\beta\) 的模数范围，固定模数的 \(o(1)\) 相对误差无法推广到所有行。

令 \(V(v)=\prod_{11<\ell\le v}(1-2/(\ell-1))\asymp(\log v)^{-2}\)。对 \(\sqrt X<r\le X\) 的真素数，用同样的分块方法排除 \(\ell\le U_0\) 上的两种标记。记 \(I_j\) 为第 \(j\) 块无命中，\(u_j\) 与 \(l_j\) 为该块分别到 \(2(j+B)\) 和 \(2(j+B)+1\) 阶的 Bonferroni 权。点态有

$$
\prod_j I_j\ \ge\ \prod_j u_j
-\sum_j (u_j-l_j)\prod_{i\ne j}u_i.
$$

这由 \(u_j\ge I_j\ge l_j\) 及乘积差的逐块展开得到。在素数的局部模型中，每枚 \(\ell\) 的两种标记占 \(2/(\ell-1)\)。取大的固定 \(B\)，模型中的修正相对 \(\prod_j \mathbb E u_j\) 至多 \(1/2\)，因为各块的无命中积有统一正下界，而 \(\sum_j\mathbb E(u_j-l_j)\) 的阶乘尾可任意小。全部模数不超过 \(U_0^{K+1}\)，只有 \(\log X\) 的固定幂。逐个约化类用 Siegel–Walfisz 定理，任取足够大的对数节约，覆盖 \(O(U_0^{2K+2})\) 个展开项和根之后误差仍为 \(o(XV(U_0)/L)\)。于是有 \(\gg XV(U_0)/L\) 个真素数两类都未标记，它们一律不入 \(\mathbb P^\#\)。这些素数在模 \(d\) 上只能落入 \(\varphi(d)V(z)\) 条类，取平均即得，因 \(V(U_0)/V(z)\asymp(\beta/\gamma)^2\)。[Walfisz 原文](https://doi.org/10.1007/BF01218882)

## 原窗左端候选及无守卫版本

令 \(I_X=(X+\lfloor X/2\rfloor,2X]\)，\(U=w(2X)\)，\(M=\prod_{11<\ell\le U}\ell\)，乘积取素数。用 CRT 取

$$
n\equiv4\pmod6,\qquad n\equiv b_\ell\pmod\ell\quad(11<\ell\le U).
\tag{3}
$$

还可把模 6 条件换成 \(n\equiv16\bmod30\)。两种情形在 \(I_X\) 都有 \(\asymp X/M\) 个目标。因为 \(\log M=O(U)\)，端点计数的 \(O(1)\) 误差可吸收。

若 \(q\in\mathbb P^\#,\ q\le n\)，且 \(p=n-q\) 为真陈素数，第一类标记给 \(\ell\mid p\)，故 \(p=\ell\)。第二类标记给 \(\ell_1\ell_2\mid p+2\)，真陈条件 \(\Omega(p+2)\le2\) 迫使 \(p+2=\ell_1\ell_2\)。因此所有候选都在

$$
\mathcal S_U=\{\ell:11<\ell\le U,\ \ell\ {\rm prime}\}
\ \cup\
\{\ell_1\ell_2-2:11<\ell_1<\ell_2\le U,\ \ell_1,\ell_2\ {\rm prime}\}
\tag{4}
$$

中，特别有 \(p\le U^2\)。这里按重数计因子，允许 \(p+2\) 是素数平方。平方在第一种情况下仍在候选中，在第二种情况下不可能命中两枚不同标记。

若另需 \(q+6\) 为素数，对每个候选 \(p\) 在固定行中用 \(q=n-p\) 的两根上筛即可。两条仿射式是 \(q,q+6\)，旧轮步长至多 \(30M\)，其局部移除损失 \(\ll(\log U)^2\)。上述分块筛不加标记即可给单行上界

$$
O\left(\frac{X}{M}\frac{(\log U)^2}{L^2}+X^{1/2}\right).
$$

用粗略的 \(U^2\) 个候选求和，总数是 \(o(X/M)\)。因 \(U^2=O(L)\)，主项相对费用 \(O((1+\log\log X)^2/L)\)，其余项同样可吸收。这个界覆盖全范围 \(q\le n\)，且不要求 \(q+6\) 属于选出的子集。

## 整行精确清空

### 原规则只需守卫实际左端候选

对每个 \(p\in\mathcal S_U\) 选不同的守卫素数 \(s_p\in(2U^2,4U^2]\)。可把合数候选一并守卫。上式给

$$
|\mathcal S_U|\le \pi(U)+\binom{\pi(U)}2\ll U^2/(\log U)^2,
$$

而守卫区间有 \(\asymp U^2/\log U\) 个素数。所有守卫均与 (3) 的模数互素，再令 \(n\equiv p\bmod s_p\) 对全部候选成立。联合 CRT 步长 \(\Pi_X\) 满足

$$
\log\Pi_X\ll U+U^2/\log U.
\tag{5}
$$

对 \(n\in I_X\) 的联合行，若有 \(q\in\mathbb P^\#\) 且真陈 \(p=n-q\)，由 (4) 知 \(p\) 有守卫，\(s_p\mid q\) 且 \(q\ge X-U^2>4U^2\ge s_p\)。这与 \(q\) 为真素数矛盾。此处只用 \(q\) 的真素性与入集条件，\(q+6\) 可以任意，左端小素数与平方伴随已全部计入。

在原来的 \(\gamma=1/2\) 下，(5) 给 \(\log\Pi_X=O(L/\log L)\)，故每个充分大 \(X\) 都有一整条 \(I_X\) 中的进程，含至少 \(X\exp(-O(L/\log L))\) 个目标，对该固定子集完全无真陈左表示。特别可以限制到困难类 \(n\equiv16\bmod30\)。

若用较宽的候选集，把全部素数 \(p\le U^2\) 守卫也成立。素数定理给守卫区间的素数个数是 \(\pi(U^2)\) 的两倍渐近，联合步长 \(\log\Pi_X=O(U^2)\)。这足以处理 \(\gamma=\alpha/2,\ 0<\alpha<1\)。用 (4) 才能在原 \(\gamma=1/2\) 截止下同时保证 \(\Pi_X=X^{o(1)}\)。

### 改成三标记后不需守卫

对 \(\mathbb P^\star\) 只用 (3)。第一类标记迫使 \(p=\ell\equiv1\bmod6\)，继而 \(q\equiv3\bmod6\)。若 \(q\) 为素数只能 \(q=3\)，而 \(w(3)<13\)，故它没有任何入集标记。第二类标记使三枚不同素数整除 \(p+2\)，排除了真陈条件。于是整个旧轮行对 \(\mathbb P^\star\) 都无表示，目标数 \(\asymp X/M\ge X\exp(-O(U))\)。所付删失仍由 (2) 控制。

### 任意慢的删失截止

给定任意 \(g(X)\to\infty\)，令 \(G(v)=\max(1,\inf_{t\ge v}g(t))\)，改用一次固定的单调截止

$$
w(r)=\min\{(\log(3+r))^{1/2},\ [\log(2+G(r/2))]^{1/3}\}.
$$

对固定形状只需在 \(t\ge\sqrt X\) 处取 \(w_-=w(c_{\mathcal F}\sqrt X)\to\infty\)，同一证明仍保住所有固定模仿射主项。守卫法有 \(U=w(2X)\le[\log(2+G(X))]^{1/3}\)，故 \(\log\Pi_X=O((\log(2+G(X)))^{2/3})=o(\log G(X))\)，同时仍有 \(\log\Pi_X=O(L/\log L)\)。这样每个充分大 \(X\) 的整行就给 \(\gg X/g(X)\) 个失败目标，无需选取尺度子列。这里无表示是针对由相应 \(w\) 所定义的素数子集。完整真素数库可在该行用被删掉的右端。
