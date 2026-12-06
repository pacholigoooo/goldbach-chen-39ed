# 同点 \(Y\)-粗条件下 .03 短面的负主项

在困难 B 行的真实 \(n,t,\pm\) 上，令 \(L=\log X,\ J=1+\log L,\ Y=\exp(\sqrt L)\)，保持原硬窗主弧 \(\lambda=10^{-7}\)。令 \(I=\log(23/18)\)。在项目 Dirichlet GRH 下，给完整 \(\mu(w)G(w)\) 的短 \(e\mid p/r,\ e\le X^{.03}\) 面插入 \(P^-(w)>Y\)，其首项在原双根单位中是
\[
                    -\frac{2I}{\sqrt L}\,\mathcal Z_{B_{\pm,t}}(n).
\]
可同时给 \(p\) 加 \(Y\) 以下的粗筛或低素 Bonferroni 权。下面保留精确整数核，并给出辨别这个负号所需的误差。实际右臂及其伴随均留在该核内。移动 \(e\) 截点后的真余素范围另见[同一真带的移动截点](SubpowerMovingFrontier.md)。

## 同一目标上的断言

固定相容轮 \(210\mid W,\ w=b+Wi,\ p=5w-2\in(X/2,X]\)，\(v=n-p=5u-2\in(5X/6,7X/8]\)。\(X+\lfloor X/2\rfloor<n\le2X,\ n\equiv16\bmod30\)。两臂 \(B=B_{\pm,t}\) 均保留真素 \(u,v+6\) 和排序真素对 \(v+8=t s_R\)。正臂用原排序三素中心和对数权，负臂用原大小双素中心和对数权。原标签范围 \(Z_0=L^{40}<t\le X^\kappa\)。\(\mathcal E\) 为任意 \(M_E\asymp X^{1-\eta}\) 个原目标，\(\eta,\kappa>0\) 在固定谱参数后取充分小；文中所有联合范数均先逐 \(n,t,\pm\) 取绝对值再求和。\(H=\prod_{\ell\le Y,\ \ell\nmid5W}\ell\)，\(r\) 遍历 \(\mathcal I=(X^{.08},X^{.10}]\) 内的真素。[物理窗与原伴随](../../Chen39CompanionFibers.md)

定义
\[
 \mathcal S_e(i)=-{\bf1}_{p\in I_p}{\bf1}_{P^-(w)>Y}\,
    \frac{\mu(w)\Lambda_2(w)}{\log^2w}\,A(p)
    \sum_{\substack{r\in\mathcal I,\ e\le X^{.03}\\re\mid p}}
                   \frac{\mu(e)\log e}{\log(p/r)},\qquad \Lambda_2=\mu*\log^2 .
                                                               \tag{1}
\]
这里允许 \(A(p)=\sum_{a\mid(p,H),\ a\le Y^{C J^2}}\lambda_a\)，任意预先给定的 \(|\lambda_a|\le1\)、固定 \(C\)。这包括 \(A=1\) 和秩 \(2\lceil J^2\rceil\) 的 Bonferroni。系数可随 \(X\) 变；以下对它们一致，固定一份左权后再选择 \(n,t\) 的测试。硬条件 \(A(p)={\bf1}_{P^-(p)>Y}\) 的公式取 \(\lambda_1=1\)。亦可在 (1) 插入 \(\mu^2(p)\)。

设
\[
 C_Y=\prod_{\ell\le Y}(1-1/\ell)^{-2}
         \prod_{\ell>Y}\big(1-1/(\ell-1)^2\big),\qquad
 b(p)=\int_{X^{.08}}^{X^{.10}}\frac{du}{u\log u\,\log(p/u)}.
\]
固定轮素已含在第一积中。精确物理核取
\[
 \mathcal K_Y(i)=-2\log Y\, C_Y\,{\bf1}_{p\in I_p}
           {\bf1}_{(wp,H)=1}\frac{b(p)}{\log^2 w}.                  \tag{2}
\]
对每个固定 \(A_0>0\)，有
\[
 \sum_{n\in\mathcal E,t,\pm}
       |((\mathcal S_e-\lambda_1\mathcal K_Y)*B_{\pm,t})(k(n))|
        \ll_{A_0,C,W} M_E X/L^{A_0}.                                \tag{3}
\]
这里的卷积采用原 \(i+j=k(n)\)。在 \(\lambda_1=1\) 时，用原 \(Z_0\) 低轮的单位 \(\mathcal Z_B\) 可写成
\[
 \sum_{n\in\mathcal E,t,\pm}
 \left|(\mathcal S_e*B)(k(n))+\frac{2I}{\sqrt L}\mathcal Z_B(n)\right|
 \ll_W \frac{M_E X J^3}{L^{11/2}}+\frac{X\sqrt{M_E}}{\sqrt L}.    \tag{4}
\]
于是同批选择的原库存若 \(\sum\mathcal Z_B\gg M_E X/L^4\)，该短面的有号合计为 \(-(2I+o(1))\sum\mathcal Z_B/\sqrt L\)。这是短面的符号，真实右库差与原题的例外数仍需估计。取 \(.085\) 替代 \(.08\) 时只须把 \(I\) 换成 \(\log(61/51)\)。[新旧两根轮比较与原单位上界](../../review-astra/逐伴随测试与两轮双根库存复核.md)

## 受限真母列的主频

在原窗 \(w\asymp X\) 上，\(\mu(w)\Lambda_2(w)\) 只在真素和异素乘积上非零。因 \(Y^2=o(X)\)，有逐整数恒等式
\[
 g_Y(w):={\bf1}_{P^-(w)>Y}\mu(w)\Lambda_2(w)
 =\mu(w)\Lambda_2(w)-2\sum_{\substack{\ell\mid w\\\ell\le Y,\ \ell\ {\rm prime}}}
        \log\ell\,\Lambda_{\mathbb P}(w/\ell),\qquad
 \Lambda_{\mathbb P}(j)={\bf1}_{j\ {\rm prime}}\log j .             \tag{5}
\]
每个被删除的整数恰出现一次。令
\[
 c_1=-\gamma-\sum_\ell\frac{\log\ell}{\ell(\ell-1)},\qquad
 c_Y^*=c_1-\sum_{\ell\le Y}\frac{\log\ell}{\ell},\qquad
 c'_m=c_Y^*-\sum_{\ell\mid m,\,\ell>Y}\frac{\log\ell}{\ell}.
\]
对物理窗的每个前缀，单位类模 \(m\) 的密度为 \(2c'_m/\varphi(m)\)。对每个 Dirichlet 字符，(5) 的射影可把所有 \(\ell\) 的主系数先求和；非主误差至多
\[
 O_\epsilon\left(X^{1/2+\epsilon}+
       \sum_{\ell\le Y}\log\ell\,(X/\ell)^{1/2}X^\epsilon\right)
       =O_\epsilon(X^{1/2+2\epsilon}) .
\]
该主项从原普通单位类密度 \(2c_m/\varphi(m)\) 减去
\(2\sum_{\ell\le Y,\,\ell\nmid m}\log\ell/(\ell\varphi(m))\)。每个 \(\ell\mid m\) 原本在单位类中没有行。非单位类的公因子恰为一枚素数 \(\ell>Y\) 时仍有 \(2\log\ell/[\ell\varphi(m/\ell)]\)；\(\ell\le Y\) 时该类为零。两个不同公因子的单点在实际 \(m<w\) 的窗外，重素因子被 Möbius 删去。这些估计只用实际小于 \(w\) 的模。由 RH 下的素数定理和分部求和，
\(\sum_{j\le Y}\Lambda(j)/j=\log Y-\gamma+O(Y^{-1/2}\log^{O(1)}Y)\)；剔除高素幂的尾同阶（也可取 \(Y^{-1/3}\) 的宽界）。故 \(c_Y^*=-\log Y+O(Y^{-1/3})\)。[原单位类级数、每字符估计与非单位格](../../Chen39QuadraticMobius.md#不带右库的进程主项以及替代筛的零频)

把 \(D=[a,re]\mid p\) 先合并，\(D\le X^{.13+o(1)}\)。为分开 \(r\) 与物理 \(p\)，可把 \(1/\log(p/r)\) 按 \(\log(p/X)\) 作任意固定阶 Taylor，再在物理核中恢复。给定 (3) 的精度后选阶；原 \(\sum_{a\mid p}1\le\tau(p)\) 和整数除数矩支付余项。每个 \(D\) 的系数在剥去物理共同核后 \(\ll 3^{\omega(D)} O(1)\)：\(r\) 的可选数有界，其余每枚素数可属 \(a,e\) 或两者。若有 \(r^2\mid p\) 的附加排除，其逐目标整数代价有固定幂余量。\(e<r\) 自动给 \((e,r)=1\)。

在规定 \(a_0/q+\beta\) 的有理弧上，设 \(x_\ell,y_\ell\) 为 \(w=0,p=0\) 两根，\(g=(q,D),\,v_0=q/g\)。对平方自由 \(q\perp W\)，用原两个根相位的乘积 \(E_{g,v_0}\)，精确系数为
\[
 \rho_D(a_0,q)=
 \frac{2(-1)^{\omega(v_0)}E_{g,v_0}}
 {\varphi(WD)\varphi(v_0)}
     \left(c'_{WD}-\sum_{\ell\mid v_0,\,\ell>Y}\log\ell\right).     \tag{5a}
\]
这由单位相位和及唯一允许的非单位素数求得；每个 \(\ell>Y\) 的两笔校正相加为 \(-\log\ell\)。只有当平方标记 \(\ell>Y\) 时，\(q=\ell^2 q'\) 才能保留原单平方系数。更高次、两枚平方或与既定轮冲突的分母为零。对原 Dirichlet 逼近取 \(q\le X^{2/3}\)，各 \(D\) 的字符正交损失 \(\le\sqrt{q/(q,D)}\)；部分求和因子 \(1+X|\beta|\)。全部真实字符余项为 \(X^{5/6+.13+o(1)}\ll X^{.97}\)，其中 \(\sum_{D\le X^{.13+o(1)}}3^{\omega(D)}=X^{.13+o(1)}\)。这里用实际 \(q(1+X|\beta|)^2\ll X^{2/3}\) 的平方根界；在 \(q=1\) 及窄弧内用该弧的指定分数。共同积分的绝对值 \(\ll_W L^{-2}\min(X,1/|\beta|)\)，总有理系数 \(\ll X^{o(1)}/q\)。原窄弧以外由此有固定幂省。取原 \(Q=X^{10^{-7}}\) 和充分小的 \(\eta,\kappa\)，Bessel 得逐 \(n,t\) 联合幂省。母列无需对 \(H\) 本身调用 GRH。[逐字符的平方根、弧外和 Bessel](../../Chen39SiftedParity.md#有理逼近与小弧上的幂次节省)

## 将两根补到同一个 \(H\)

取 \(R=\exp((\log Y)J^3)=X^{o(1)}\)。对每份指定根分配，提出 \(1/\varphi(q)\) 后，合并系数的绝对值 \(\ll L^{O(1)}C_1^{\omega(q)}\)。这来自 (5a)、\(\sum_{m\le X}3^{\omega(m)}/\varphi(m)\ll L^{O(1)}\) 与 \((q,D)\) 的高素分配。单平方也有原绝对收敛的平方标记因子。对差 \(k(n)-k(n')\ne0\) 的 Gram，先在每个分母合全部既约分子。原普通素因子上界仅须把局部常数改大；好素为 \(O(1/\ell^2)\)，坏素为 \(O(1/\ell)\)，坏素整除非零的 \(h(5Wh-2)(5Wh+2)\)，\(h=k(n)-k(n')\)。删 \(P^+(q)>Y\) 得 \(L^{O(1)}(L+(\log Y)^2)/Y\)。在 \(P^+(q)\le Y,\ q>R\) 的部分取 \(\xi=1/\log Y\)，\(\ell^\xi\le \mathrm e\)，非对角 Rankin 因子是 \(R^{-\xi}=e^{-J^3}\)。额外 \(\omega(q)\) 可吸收入局部常数。对角各为 \(L^{O(1)}\)。对 \(t\mid q\) 的被删分母，先将各 \(t\) 的 Gram 范数平方求和，每个 \(q\) 最多出现 \(\omega(q)\) 次；对 \((t,q)=1\) 用原长度 \(O(X/t)\) 的同伴随大筛。这给每一固定对数精度。所有 \(q\le R,\ P^+(q)\le Y\) 都保留，包含 \(Z_0<t\le Y\) 且 \(t\mid q\) 的频率。主弧延为物理整周期只需 \(R^{O(1)}=X^{o(1)}\)，原 \(Q\) 的幂余量足够。[共同分母上的联合测试](../../review-astra/逐伴随测试与两轮双根库存复核.md) · [平方标记的绝对核](../../Chen39SiftedParity.md#有平方分母时的-gram-及物理补轮)

在整数 \(i\) 上补齐 \(q\mid H\) 的全部项。这时没有平方分母，(5a) 的括号也不再含 \(\log q\)。先按根分配合本原分子，局部绝对值受 \(C(1/\ell+{\bf1}_{\ell\mid w p})\) 控制。补回 \(q>R\) 的绝对尾至多
\[
 L^{O(1)}e^{-J^3}\prod_{\ell\le Y}
    \big(1+C\ell^\xi(1/\ell+{\bf1}_{\ell\mid wp})\big)
 \ll L^{O(1)}e^{-J^3}C_2^{\omega(wp)} .
\]
在原窗取两个仿射列的固定阶除数矩并用 Cauchy，端点和为 \(O_W(XL^{O(1)})\)。实际右权逐点在两臂及全部真实标签相加 \(\ll L^2\)，故此步逐目标有任意对数节省。

现写 \(e=h e', h\mid H,\ (e',WH)=1\)。每个低素上的完整 Ramanujan 反演是有限群恒等式。低模 \(a,h\) 的部分给 \({\bf1}_{[a,h]\mid p}\)，天然素数根给 \({\bf1}_{(w,H)=1}\)，归一为 \(W H/(\varphi(W)\varphi(H))\)。对高模 \(r e'\) 留密度 \(1/((r-1)\varphi(e'))\) 及系数 \(2c'_{Wr e'}\)。这一步在物理一行上先合并 \(a\)，故出现原来的 \(A(p)\)，其绝对值 \(\le\tau(p)\)。高素修正
\[
            |c'_{Wr e'}-c_Y^*|\le \log(r e')/Y .
\]
对其余倒数与低行取绝对、使用固定阶整数除数矩后，误差仍有任意对数节省。到此才对短 \(e'\) 作一阶 Möbius 求和。[整数反演及原短面](../../normal-sol/39ed-粗合数真两素层的单侧与长除数.md#短部的物理主项)

## 高部的一阶矩与相对原单位的符号

低部 \(h>X^{.015}\) 的大除数可先删去。对平方自由 \(h\mid H\) 与固定整数 \(j\)，
\[
 \sum_{\substack{m\le X\\h\mid m}}\tau(m)^j
 \ll_j(X/h)\tau(h)^j L^{O_j(1)},\qquad
 \prod_{\ell\le Y}(1+2^j\ell^{-1+\xi})\ll_j L^{O_j(1)}.
\]
Cauchy 处理另外一个仿射列的除数权，用 \((\sum_{h\mid p}b_h)^2\le\tau(p)\sum_{h\mid p}b_h^2\)。由 \(X^{-.015\xi}=\exp(-.015\sqrt L)\) 得任意对数精度，补回同一低尾也如此。对于余下的 \(T=X^{.03}/h\ge X^{.015}\)，写 \(N=WHr\)，有
\[
 \sum_{(d,N)=1}\frac{\mu(d)}{\varphi(d)d^z}
 =\zeta(1+z)^{-1}K_N(z),\quad
 K_N(z)=\prod_{\ell\mid N}(1-\ell^{-1-z})^{-1}
    \prod_{\ell\nmid N}\left(1-\frac{\sum_{b\ge1}\ell^{-b(1+z)}}{\ell-1}\right).
\]
在 \(\Re z=-2/\log Y\) 处绝对系数范数 \(\ll L^{O(1)}\)，因为所有 \(\ell\le Y\) 有 \(\ell^{2/\log Y}\le\mathrm e^2\)，后积绝对收敛，\(r>X^{.08}\) 也无影响。把 \(K_N\) 的系数与 \(\mu(m)/m\) 卷积，前半 \(d\le\sqrt T\) 用 RH 的 Mertens 尾，后半用 \(T^{-1/(2\log Y)}L^{O(1)}\)，对固定阶的对数导数也成立。故零阶高和为 \(O_{A_0}(L^{-A_0})\)，带 \(\log d\) 的一阶高和为 \(-K_N(0)+O_{A_0}(L^{-A_0})\)。乘 \(\log h\) 的零阶项可按同样精度支付。于是 \(\sum_{h\mid(p,H)}\mu(h)={\bf1}_{(p,H)=1}\) 强制第二个物理根，对该集合 \(A(p)=\lambda_1\)。硬低筛也可以先用偶秩 Brun 换回；其逐目标费用 \(XL^{O(1)}2^{-2\lceil J^2\rceil}\)。若须附加 \(\mu^2(p)\) 而原 \(p\) 未先粗筛，截 \(\sum_{g^2\mid p}\mu(g)\) 至 \(g\le L^D\)，\(D\) 随所求精度取够大。大平方除数以倍数总数 \(O(X/L^D+\sqrt X)\)、Cauchy 和固定阶除数矩支付；在小平方的加法相位上沿用同一调制、联合 Gram 及真实标签范数，花 \(O(L^D)\) 可由 (3) 的任意中间精度吸收。回到 (2) 时 \(g\le L^D<Y\)，只有 \(g=1\) 可存留。

在 \(z=0\) 的有限 Euler 因子给出精确归一
\[
 \frac{W H}{\varphi(W)\varphi(H)}
             \frac{K_{WHr}(0)}{(r-1)C_Y}=\frac{1}{r-2}.
\]
因此真实物理核先是
\[
 \frac{2c_Y^* C_Y\,\lambda_1}{\log^2 w}\,
       {\bf1}_{p\in I_p}{\bf1}_{(wp,H)=1}
        \sum_{r\in\mathcal I}\frac{1}{(r-2)\log(p/r)} .
\]
在 \(r>X^{.08}\) 上对真素前缀用 GRH 及分部求和，该和等于准确的 \(b(p)\) 加 \(O_W(X^{-c})\)，某个固定 \(c>0\) 对所有物理 \(p\) 一致。与 \(c_Y^*=-\log Y+O(Y^{-1/3})\) 合起来即 (2)、(3)。任何声称达到任意对数精度的式子在此须保留 \(b(p)\) 与 \(\log^2w\)。

设 \(\mathcal Z_{Y,B}\) 是 (2) 的两粗根和将权改为 \(C_Y/(\log p\log w)\) 后得到的实际右库存。逐点
\[
  2\log Y\,b(p)\frac{\log p}{\log w}
          = \frac{2I}{\sqrt L}+O_W(L^{-3/2}).
\]
应用既有双根轮比较（该证明的 \(R_*=(\exp((\log Y)J^2))\) 在本处仍是 \(X^{o(1)}\)），\(\sum_{n,t,\pm}|\mathcal Z_{Y,B}-\mathcal Z_B|\ll_W X\sqrt{M_E}+M_EX/L^{20}\)。原 \(Z_0\) 轮的逐目标总量 \(\ll_W XJ^3/L^4\)。合起来得 (4)。

也可直接看 (2) 在每个目标的大小。原整数六根为 \(w,p,u,v+6,v,v+8\)，互异，固定坏素的倒数 Euler 损失 \(J^{O_W(1)}\)。在固定小幂以下指定 \(v,v+8\) 的好小素因子（分别至多三和二枚），各给同一进程；总倒数成本 \(J^{O(1)}\)。对余下四条右式筛至固定小幂，对额外两条左式只筛至 \(Y\)。普通上筛的模型 \(\ll_W J^{O(1)}L^{-4}(\log Y)^{-2}\)，取固定足够小的幂使所有进程取整误差 \(O(X^{.8})\)；或对两个不相交的素区间分别作非负上筛，低区间六根至 \(Y=X^{o(1)}\)，高区间四根至固定小幂。乘原右权 \(O(L^2)\)、再乘 (2) 的幅度 \(O((\log Y)^3/L^3)\)，每目标全部标签的核绝对和 \(\ll_W XJ^{O_W(1)}/L^{9/2}\)。这是物理核的逐目标界，谱到核仍取 (3) 的联合量词。[同轮六根的进程上筛](PositiveLongLayer.md#不设小因子下端的整层)

系数、两根反演、三个高矩及移动截点的整数复算见 [CheckSubpowerShortFaces.py](CheckSubpowerShortFaces.py)。
