# 真实半素中心上同一类群特征的四阶余项

设 \(q\in[X,2X]\)，\(q\equiv5\pmod6\)，\(5\nmid q(q+6)\)。取 \(D=1-4q\)、\(\alpha=(1+\sqrt D)/2\)、\(\mathcal O=\mathbb Z[\alpha]\)。以下例外按整数 \(q\) 一次计数，允许原目标 \(n\)、真陈左端和两条真实伴随的任意零一约束。中心都是素数或异素半素数时，可在一段明确的因子范围内将双素指标写成同一枚类群特征的四次多项式平均，误收总数有幂次节省。[二阶矩的三个范数方程](Chen39SharedCurveOrder.md) · [困难目标上的四阶碰撞](Chen39ClassCharacterTwistsAudit.md)

## 两个小素因子上的类关系

取奇素数 \(r\mid q,\ s\mid q+6\)。由 \(q\equiv5\pmod6\) 得 \(r\ne s\)。两素数在 \(\mathcal O\) 中均分裂且不碰导子。任选其上一枚素理想 \(\mathfrak r,\mathfrak s\)。固定正整数 \(j,k\)。在 \(R\le r<2R,\ S\le s<2S\) 的二倍盒中，使
\[
         [\mathfrak r]^{2j}=[\mathfrak s]^{\pm2k}
\]
对至少一种取向成立的整数 \(q\) 至多有
\[
  O_{j,k,\eta}\!\left(X^\eta\left(\sqrt X+
         \frac{R^{j+1}S^{k+1}}{\sqrt X}\right)\right),
       \qquad \eta>0.                                                   \tag{1}
\]
这里 \(r,s\le 3X\)，所以初等除数界的损失可收进 \(X^\eta\)。\(q\) 的其余因子可任意。只有一个因子轴时同理，关系 \([\mathfrak r]^{2j}=1\) 的相应上界为 \(O_{j,\eta}(X^\eta(\sqrt X+R^{j+1}/\sqrt X))\)，在任一中心均可用。

类关系给出范数 \(B^2\)、\(B=r^js^k\) 的主整理想。它在 \(r\) 只取一侧，在 \(s\) 也只取一侧，所以不可能被 \(r\mathcal O\) 或 \(s\mathcal O\) 整除。把生成元写成 \(x+y\alpha\)，置 \(V=2x+y\)，则
\[
              V^2+(4q-1)y^2=4B^2.                                      \tag{2}
\]
有 \(y\ne0\)，否则生成元为有理整数。若 \(r\mid y\)，由 (2) 得 \(r\mid V\)，从而 \(r\mid x\)，与单侧分解矛盾。对 \(s\) 相同。因此 \((y,rs)=1\)。取 \(1\le |y|\ll B/\sqrt X\)，对每个这样的 \(y\) 必有
\[
       V^2\equiv4B^2\pmod{y^2},\qquad
       V\equiv\pm y\pmod r,\qquad V\equiv\pm5y\pmod s.                 \tag{3}
\]
第一式在每个奇素数幂上至多有两根。在 \(2^{2a}\Vert y^2\) 上，\(a=1\) 时至多两根。\(a\ge2\) 时先令 \(V=2w\)，将 \(w^2\equiv B^2\bmod 2^{2a-2}\) 的至多四根各提升两次。因此 (3) 合起来在模 \(y^2rs\) 上只有 \(O(2^{\omega(|y|)})\) 个类。

当 \(|y|\le B/(3\sqrt X)\) 时，(2) 给 \(|V|\asymp B\)，\(X\le q\le2X\) 允许的 \(V\) 落在两段总长 \(O(Xy^2/B)\) 的区间。这由两端的平方差除以对应正根之和得到。其余 \(|y|\) 用全长 \(4B\ll Xy^2/B\) 即足。因此固定 \(y,r,s\) 最多有 \(O_{j,k,\eta}(X^\eta(1+X/(Brs)))\) 个 \(V\)。由 \(V,y,B\) 可唯一恢复 \(q\)。若有解则 \(B\gg\sqrt X\)。计入 \(y\) 的数目，每对 \(r,s\) 的整数费用为
\[
              O_{j,k,\eta}\!\left(X^\eta
                  \left(\frac{\sqrt X}{rs}+\frac B{\sqrt X}\right)\right).
\]
盒中至多 \(O(RS)\) 对，得到 (1)。单轴证明从 (3) 中去掉另一枚素数即可。范数 \(q+6\) 的轴须保留 \(\pm5y\)。

## 带真伴随的单特征有号计数

对 \(t=q,q+6\) 记 \(F_t(\chi)=\sum_{\operatorname{Norm}\mathfrak a=t}\chi([\mathfrak a])-2\)，对 \(\mathcal O\) 全部类群特征取均匀平均。固定 \(0<\epsilon<1/2\)。只收两中心各为素数或异素半素数的整数。当两中心都合时加上条件 \(rs\le X^{1/2-\epsilon}\)，\(r,s\) 分别为它们的小素因子。当至少一中心为素时无需这一乘积条件。记这份集合为 \(E_X\)。存在 \(\delta=\delta(\epsilon)>0\)，使除至多 \(O_\epsilon(X^{1-\delta})\) 个 \(q\in E_X\) 外逐点有
\[
 \mathbb E_\chi
 \left(1-\frac{F_q(\chi)^2}{2}\right)
 \left(1-\frac{F_{q+6}(\chi)^2}{2}\right)
                  =\mathbf1_{\mathbb P}(q)\mathbf1_{\mathbb P}(q+6).    \tag{4}
\]

扣掉原来 \(O(\sqrt X\log^{15}X)\) 个二阶例外。在真素轴 \(F_t=0\)。在异素半素轴 \(F_t=\chi(g_t)+\chi(g_t^{-1})\)，其中 \(g_t=[\mathfrak r]^{\pm2}\) 或 \([\mathfrak s]^{\pm2}\)，且 \(\mathbb E F_t^2=2\)。原中心的一个主理想选中了两个分裂素因子的一侧，反转一枚的取向恰改变其类两次。一个素轴就足以使 (4) 成立。两轴均合时，平方展开的常数项由各自的 2 给出。多余项只在 \(g_q^2=g_{q+6}^{\pm2}\) 时出现。将 (1) 用于 \(j=k=2\)，再对 \(O((\log X)^2)\) 个盒求和，此处的额外例外数为
\[
           O_{\epsilon,\eta}\bigl(X^\eta(\sqrt X+X^{1-3\epsilon})\bigr).
\]
取小 \(\eta\) 即可吸收盒数并取得固定 \(\delta>0\)。在此子库中始终有 \(|F_t|\le2\)。因此 (4) 左侧乘任意 \(0\le w_n(q)\le1\) 求和，全部误差仍为 \(O_\epsilon(X^{1-\delta})\)，对每个 \(n\) 同时成立。特别可选真陈 \(p=n-q\)、\(q+2,q+8\in P_2\) 的原掩码。要由此解题，还须把同一份实际有号和从下方估到超过这笔误差。

对任何有限阶数集合，在满足 \(R^{j+1}S^{k+1}<X^{3/2-\epsilon}\) 的各盒可同时应用 (1)。如果单轴阶数也分别满足相应条件，所选非零 Laurent 单项式的特征期望与两个独立均匀圆周变量相同。四阶的真实有限碰撞落在允许删去的整数中。[四阶例子与两个范数](Chen39ClassCharacterTwistsAudit.md)

在 \(30000\le q\le60000\) 对 \(r,s\in\{7,11,13,17,19\}\)、\(r\ne s\) 直接枚举 (2)，并独立先固定 \(r,s,y\)、按 (3) 反求 \(q\)，得到相同的 15 组 \((q,r,s,|y|,|V|)\)，分属 14 个 \(q\)。在真实困难目标 \(378712966\) 的已知四阶碰撞上，两种计数均给 \((|y|,|V|)=(3,52205)\)。[两种整数枚举](CheckChen39ShortFactorMoments.py)
## 判别式带一枚大素数时的四阶范围

仍取 \(d=4q-1,\ T_0=RS\)。固定 \(0\le\nu<1/3\)，只计 \(d\) 有一枚 \(P\gg X^{1-\nu}\) 的素因子的底数。此时使 \([\mathfrak r]^4=[\mathfrak s]^{\pm4}\) 的底数个数可上盖为
\[
    O_{\eta,\nu}\!\left(X^\eta
        \left(\sqrt X+\frac{T_0^2 X^{3\nu/2}}{\sqrt X}\right)\right).
                                                        \tag{5}
\]
因此在这一真实判别式子库内，旧的未校正同特征四阶量在 \(rs\le X^{3(1-\nu)/4-\epsilon}\) 时亦只有幂次例外。这里容许 \(d\) 有平方因子。没有证明原双伴随库在此判别式条件下仍有正量；新的特征平方校正在该条件之外也保持逐点精确。[全部因子尺度的有号校正](Chen39CharacterSquareCorrection.md)

写 \(t=rs,\ d=d_0 f^2\) 且 \(d_0\) 平方自由。前节的主范数方程为
\[
 V^2+d y^2=4t^4,\qquad y\ne0,\qquad (Vy,t)=1.
\]
两个正整数 \(2t^2\pm V\) 的乘积是 \(d y^2\)，它们的最大公约数整除 4，因为 \(t\) 为奇数且 \((V,t)=1\)。\(P^2>d\) 对充分大的 \(X\) 成立，故 \(P\mid d_0\) 且只整除上述两个数中的一个。将另一个写成 \(e u^2\)，\(e\) 平方自由。\(e\) 的所有奇素因子都整除 \(d_0/P\)，于是 \(ef^2\le2d/P\ll X^\nu\)。由 \(u^2\mid d_0(fy)^2\) 得 \(u\mid fy\)。令 \(z=|fy|/u\)，有
\[
             e^2u^2+d_0 z^2=4et^2,\qquad (z,t)=1.             \tag{6}
\]
每个奇素数 \(\ell\mid e\) 都恰好一次整除 \(d_0\)，且 \(\ell\nmid t\)。式 (6) 在 \(\ell^2\) 上给 \(\ell\nmid z\)。若 \(2\mid e\)，同式模 16 给 \(4\nmid z\)。对 \(e\) 为奇数的情况，\(e^2u^2\equiv4et^2\bmod 2^{2v_2(z)}\) 的右侧恰有两次 2 因子，根数一致至多 8。因此 (6) 在 \(z^2\) 上对 \(u\) 一共只有 \(O(2^{\omega(z)})\) 个余类。再乘 (6) 以 \(f^2\)，用 \(d\equiv-1\bmod r,\ d\equiv-25\bmod s\)，得 \(feu\equiv\pm z\bmod r,\ feu\equiv\pm5z\bmod s\)。\(fe\) 在 \(t\) 上可逆。这些条件合并到模 \(tz^2\)，只有 \(X^{o(1)}\) 个余类。

在 \(e\asymp E,\ f\asymp F,\ t\asymp T_0\) 的二倍盒中，\(z\ll T_0 F\sqrt{E/X}\)。对每个 \(r,s,e,f,z\)，\(u\) 距上端 \(2t/\sqrt e\) 至多
\[
             O\!\left(\frac{Xz^2}{F^2 E^{3/2}T_0}\right),
\]
这直接由 (6) 的平方差分解得到，包括 \(u\) 接近零的情形。该盒内 \(u\) 的选择数至多 \(X^{o(1)}(1+X/(F^2E^{3/2}T_0^2))\)。一旦定下 \(u,z,e,f,t\)，式 (6) 唯一恢复 \(d_0,q\)。将上述界乘以 \(O(T_0 EF\cdot T_0F\sqrt{E/X})\)，得到 \(X^{o(1)}(\sqrt X+T_0^2F^2E^{3/2}/\sqrt X)\)。由 \(F^2E\ll X^\nu\) 并合并对数个盒，即得 (5)。
