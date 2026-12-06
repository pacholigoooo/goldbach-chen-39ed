# 真素母列上的九次有向除数核

令 \(q\) 为素数，\(t=q+6\)，且 \(m=qt\) 平方自由。于是 \(q\ge5\)、\((q,t)=1\)。记 \(k=\omega(m)\)，\(z_d=1-2\log d/\log m\)，\(z=z_q\)，\(B=1-z\)，以及
\[
a=\frac{\log q}{\log m}=\frac B2,\qquad
b=\frac{\log t}{\log m}=\frac{1+z}{2}.
\]
以下权可以逐点乘实际左陈条件 \(C(n-q)\)、两条真实右伴随条件 \(\Omega(q+2),\Omega(q+8)\le2\)，以及原轮和物理窗。有限分解只依赖 \(q,t\)。

## 九次多项式及有理常数

令 \(h(y)=(c_3y^3+c_5y^5+c_7y^7+c_9y^9)/D_h\)。表内三组系数都满足 \(h(1)=1\)。

| \(\rho\) | \((c_3,c_5,c_7,c_9)/D_h\) | 全段单向模型积分 |
| --- | --- | --- |
| \(1/10\) | \((39515,-71232,51900,-14000)/6183\) | \(5/1374\) |
| \(1/8\) | \((24395,-44268,32640,-8960)/3807\) | \(11/2538\) |
| \(11/60\) | \((140035,-257908,195600,-56000)/21727\) | \(1415/130362\) |

设 \(v=u(1-u)\)。四个对称幂 \(u^j+(1-u)^j-1\) 由 \(P_j=P_{j-1}-vP_{j-2}\)、\(P_0=2,P_1=1\) 展开。带入各组系数，逐项得到
\[
h(u)+h(1-u)-1=G_\rho(v):=C_\rho v(1/4-v)(v-\rho)^2,\qquad
C_\rho=\frac{3}{6/35-9\rho/35+3\rho^2/20}.
\tag{1}
\]
取 \(\rho=1/8\) 时，将 \(s=v-1/8\) 代入 (1) 得到
\[
G_{1/8}(v)=\frac{8960}{423}s^2(1/64-s^2),\qquad
\max_{0\le v\le1/4}G_{1/8}(v)=\frac{35}{27072}.
\]
标准单向独立素积模型中的负额积分为
\[
\int_\eta^{1/2}\frac{G_\rho(u(1-u))}{u(1-u)}\,du.
\tag{2}
\]
当 \(\eta=0\)，四个积分 \(\int_0^{1/2}(u(1-u))^j\,du\) 依次为 \(1/2,1/12,1/60,1/280\)，所以 (2) 等于 \(C_\rho(\rho^2/24-\rho/120+1/1680)\)。对 \(\rho=11/60,\ \eta=337/2000\)，将有理下端代入原函数，严格有 \(233/10^6 < (2) <234/10^6\)。式 (2) 使用模型密度，下面的符号界为逐点定理。[有理复算](CheckChen39NinthKernelRationalAudit.py)

## \(q\) 和 \(q+6\) 的精确尺度

定义
\[
g_q(y)=h(y/B)+A_q y^3,\qquad A_q=1-h(1/B).
\tag{3}
\]
因此 \(g_q(1)=1\)，零点至少三次消失。各组 \(h(1+s)\) 的九个非恒 Taylor 系数均严格为负，所以 \(A_q\ge0\)。各组 \(h(y)\ge0\) 于 \(0\le y\le1/4\)。证书用 \(c_7>0,c_5,c_9<0\) 和 \(c_3+c_5/16+c_9/4096>0\) 检查这一点。又
\[
0<z/B=\frac{\log(1+6/q)}{2\log q}
\le\frac{\log(11/5)}{2\log5}<\frac14.
\tag{4}
\]
最后一个不等式等价于 \((11/5)^2<5\)。

记 \(S_j=\sum_{d\mid m,\ d<\sqrt m}\mu(d)z_d^j\)。当 \(t=rs\) 为异素半素数，半边的除数恰为 \(1,q,r,s\)。确实，\(r,s\le t/2<\sqrt{qt}\)，而 \(qr,qs>\sqrt{qt}\)，\(t>\sqrt{qt}\)。这时 \(z_r+z_s=B\)。取 \(u=z_s/B\in[0,1]\)，同一个奇核逐点给出
\[
\begin{aligned}
\sum_{d\mid m,\ d<\sqrt m}\mu(d)g_q(z_d)
&=1-g_q(z)-g_q(z_r)-g_q(z_s)\\
&=-G_\rho(u(1-u))-h(z/B)-A_q(z^3+z_r^3+z_s^3)\le0.
\end{aligned}
\tag{5}
\]
当 \(t\) 为素数，半边为 \(1,q\)，这个奇核给 \(1-g_q(z)\le1\)。在 \(q\asymp X\) 物理窗内，\(z=O((X\log X)^{-1})\)、\(A_q=O(z)\)，真点权为 \(1-O(z^3)\)，(5) 的两个修正项合计为 \(O(z)\)。

写 \(\alpha=\log r/\log t\)，\(r\le s\)。精确关系为
\[
u=\frac{(1+z)\alpha-z}{B}
=\alpha-\frac{(1-2\alpha)z}{B}.
\]
所以从 \(\alpha\) 换到 \(u\) 付 \(O(z)\)，从 \(\log_X r\) 换到 \(\alpha\) 付 \(O(1/\log X)\)，对物理窗一致。两项费用只出现在把有限权与模型积分或指数截段比较时。(5) 的符号不使用这些近似。

## 任意平方自由秩

以下固定 \(\rho=11/60\)。奇支取 (3) 的半边和，偶支取 \(5S_4-4S_6\)，合记 \(W\)。若 \(x_i=\log r_i/\log m\) 遍历素因子，则在 \(j\equiv k\bmod2\) 时
\[
S_j=2^{k-1}j!\,[Y^j]\prod_{i=1}^{k}\sinh(x_iY).
\tag{6}
\]
由全除数和的指数生成函数可直接得到 (6)。互补项的权相同，故全和除以二即为半和。于是 \(S_j=0\) 当 \(j<k\)，其余同奇偶的 \(S_j\) 非负。

偶支 \(k=2\) 给 \(1-5z^4+4z^6\le1\)。\(k=4\) 给 \(S_4(5-20\sum_i x_i^2)\le0\)，因为 \(\sum_i x_i^2\ge1/4\)。\(k=6\) 给 \(-4S_6\le0\)，从 \(k=8\) 起全为零。

奇支 \(k=3\) 已由 (5) 支付。\(k=9\) 只剩负的九次系数，从 \(k=11\) 起全为零。\(k=7\) 用
\[
\frac{S_9}{S_7}=12\sum_i x_i^2
\ge 12(a^2+b^2/6)\ge (7/2)B^2
> (489/140)B^2.
\]
右端是七次与九次的系数阈值，因为 \(195600/56000=489/140\)，两系数的尺度因子分别为 \(B^{-7},B^{-9}\)。

对于 \(k=5\)，设 \(w_i\) 为 \(t\) 的四个因子的归一对数，\(\sum_iw_i=1\)，令 \(p_j=\sum_i w_i^j\)、\(D=(2b/B)^2\ge1\)。由 (6) 得到 \(S_7/S_5=7\sum x_i^2\) 及 \(S_9/S_5=42(\sum x_i^2)^2-(84/5)\sum x_i^4\)。以 \(C_\rho S_5 B^{-5}\) 为正归一量，奇支精确为
\[
F(D)=\rho(1-\rho)/5-3/80+\frac{23}{240}Dp_2
-\frac7{24}D^2p_2^2+\frac7{60}D^2p_4.
\tag{7}
\]
加法修正 \(A_qS_3\) 为零。式 (7) 关于 \(D\) 为凹二次，且 \(F'(1)<0\)。若 \(p_2\ge7/25\)，用 \(p_4\le p_2^2\) 得 \(F'(1)/p_2\le23/240-(7/20)(7/25)<0\)。若 \(p_2\le7/25\)，每个 \(w_i\le1/4+\sqrt{3(p_2-1/4)/4}\le2/5\)，故用 \(p_4\le(4/25)p_2\) 仍得严格负界。

在 \(D=1\)，令 \(\epsilon_i=w_i-1/4\) 与 \(s=\sum_i\epsilon_i^2\)。四维零和向量可写成
\[
\frac12(U+V+Z,\ U-V-Z,\ -U+V-Z,\ -U-V+Z).
\]
于是 \(s=U^2+V^2+Z^2\)，\(\sum_i\epsilon_i^3=3UVZ\le s^{3/2}/\sqrt3\)，且 \(\sum_i\epsilon_i^4=s^2/4+U^2V^2+U^2Z^2+V^2Z^2\le7s^2/12\)。由此
\[
p_4+\tfrac34p_2-\tfrac52p_2^2
\le \frac3{64}+s\left(-\tfrac18+\sqrt{s/3}-\tfrac{23}{12}s\right)
\le\frac3{64}-\frac{15}{184}s.
\]
代回 (7) 得 \(F(1)\le -1/288000+(-7/736+1/120)s\le -1/288000\)。这给所有 \(D\ge1\) 的严格负界。综上，\(W(q)\le\mathbf1_{t\ {\rm prime}}\) 对整个平方自由真素 \(q\) 母列逐点成立。

前两组系数的用途是 \(t\) 已限制为真素或异素半素。它们不能代入任意奇秩。例如 \(\rho=1/10\) 的总秩 \(7\) 反例是 \(q\) 的归一因子趋于 \(1/2\)、\(t\) 的六因子等分时，七次与九次阈值为 \(51900/14000>7/2\)。此外，即使改用其他安全奇核，也仍须给偶秩使用偶核。在 \(\rho=1/5\) 的同族核，\(t\) 的五因子等分极限给同一奇核值 \(8192/21875>0\)。

## 物理窗内的进程门槛

在 \(q\) 真素、\(t\) 真素或真半素并且半素小因子 \(r\le X^\gamma\) 的库上，令 \(\nu(q)=1-5z^4+4z^6\)，令 \(D_q(r)\) 为 (5) 的三个非负项之和。若 \(\gamma<1/2\)、\(q\asymp X\)，则 \(t\) 的半素大因子 \(>X^\gamma\)，所以有精确短标式
\[
W(q)=\nu(q)-
\sum_{\substack{r\le X^\gamma\\r\mid q+6,\ r\ {\rm prime}}}
\bigl(\nu(q)+D_q(r)\bigr).
\tag{8}
\]
困难行的预定标签 \(\ell\asymp\log X\) 若要求 \(\ell\parallel q+2\)，按 \(q\bmod\ell^2\) 展开为 \(\ell-1\) 个提升，从而短标进程的合模至多 \(1050\ell^2r\ll X^\gamma(\log X)^2\)。对于已取得的 \(\gamma=.48\) 支撑，这低于所有固定指数 \(>.48\) 的模级。其预选库存中两个右商只保证低粗度。将两个真伴随掩码放回后，(8) 仍逐点成立，正库存及同点加权标记和需要另证。[分段支撑和原目标量词](fast-sol/Chen39SegmentedSecondPrime.md#单素校准与原目标的量词)

没有幂次上限时，(8) 的全标记可延伸到 \(\sqrt t\)。选小于 \(r\) 的模级会遗漏小因子为 \(r\) 的半素点，其漏项是 \(\nu(q)+D_q(r)=1+o(1)+D_q(r)\)，即使 \(D_q(r)\) 因近平衡趋零也如此。因此只用较短除数的点态式需要另付未标半素带。对于 \(q\asymp X\)，若能在同库存上独立上界 \(X^{1/2-\theta}<r\le\sqrt t\) 的点数，标记即可只到 \(X^{1/2-\theta}\)；尾费用是该计数乘一个有界常数。既有真左粗支撑上的有筛上界在它自己的单位给 \(O((\theta+(\log X)^{-1})M_n)\)，量词和粗度见原式 (23)–(25)。因此接近半级是全标记式的无尾上限，并非原问题或截断法的必要假设。右端两真伴随下仍需实际正余额。[已有同点近平方上价](astra-central/marked-loss-1203/PhysicalJointLambda2.md#去掉联合莫比乌斯只保留两枚真实短因子)

在困难 A 行 \(q=5u-8\) 中，固定短标 \(r\) 后换到余素 \(s=(q+6)/r\)。原轮给 \(q\equiv647\bmod1050\)，故 \(r\) 与 1050 互素。标签 \(\ell\mid q+2\) 给 \(q+6\equiv4\bmod\ell\)，故 \(r\ne\ell\)。对每个相容提升 \(q\equiv c\bmod 1050\ell^2\)，余素满足
\[
s\equiv r^{-1}(c+6)\pmod {1050\ell^2}.
\tag{9}
\]
在 \(s\) 坐标中，原轮和标签提升只用对数级模数。该进程上要保留 \(s,rs-6,(rs+2)/5,(rs-4)/\ell\) 的同时真素性，以及 \(p=n+6-rs\) 真陈。特别是 \(5u-2=rs\) 正是被标的合数中心，余素条件作用在 \((5u-2)/r=s\)。若 \(r\mid n+6\)，则原物理窗内 \(p\asymp X>r\)，该行的真素左端为空。若 \(r\mid n+8\)，则 \(r\) 是左伴随的实际标签，不能按单位根移除。式 (9) 把大的单标模数换成了短区间和同时素数条件，在这里单素进程分布仍只处理其中一式。

## 公开主分支核对

以公开主分支提交 \(272fa80283d8b394609da4b3e6e7ec3dae907b65\) 为准，较此前 \(bf244ed77ba6020a28bf3540c215b841365cb7e2\) 的新增验证中，两个 Goldbach 条目都是固定偶数 \(N\) 上 \(N-p\) 的带号上界。平方层定理对 \(d\le(\log\log N)^2\) 加总，另一条定理对 \(t^{\omega(N-p)}\mu(N-p)\) 给前缀绝对值界。两条推导均经 \( \mathrm{New.zeros\_on\_line}\) 调用固定导入包中的 \( \mathrm{New.grh}\)，其原声明为有证明体的定理。两条结论的支持量词不含同时陈掩码或固定正向差六。[公开提交差异](https://github.com/CGandGameEngineLearner/goldbach-proofs/compare/bf244ed77ba6020a28bf3540c215b841365cb7e2...272fa80283d8b394609da4b3e6e7ec3dae907b65) · [平方层定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/272fa80283d8b394609da4b3e6e7ec3dae907b65/lean/Conjectures/Goldbach/BlueMoebiusSquareLayerSum.lean#L256) · [带衰减的反射前缀定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/272fa80283d8b394609da4b3e6e7ec3dae907b65/lean/Conjectures/Goldbach/BlueReflectedDampedMoebiusPrefixes.lean#L203) · [半平面调用](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/272fa80283d8b394609da4b3e6e7ec3dae907b65/lean/Conjectures/Goldbach/LiouvilleReflectedMoments.lean#L25561) · [固定导入包的原声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/272fa80283d8b394609da4b3e6e7ec3dae907b65/lean/Migrated/lsernau/grh-lean/grh_show_term/src/New/Reduction/OneSidedBound.lean#L239)

开放 PR #7991 只把已给定的单个 von Mangoldt 进程误差从奇模 \(m\) 转到偶模 \(2m\)，额外 \(\log X\)。其底层已合入引理适用于任意奇代表元 \(c\)，包括困难轮 \(c=647>525\)，并且只差 \(2\) 的幂贡献。它可用于裸的单素母列，或化简 (9) 的奇偶表示，合模的幂次大小不变。 [开放 PR](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7991) · [已合入的两进程差界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/272fa80283d8b394609da4b3e6e7ec3dae907b65/lean/Conjectures/Cuts/Task337d615f8aa953b0dd273b3b.lean#L3)
