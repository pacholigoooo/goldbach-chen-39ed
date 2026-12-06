# 固定差六四元层的双角及增长同余

## 四元格点的均匀渐近

记 \(Q(x,y,z,w)=z^2+2w^2-x^2-4y^2\)，\(B=\sqrt X\)。固定光滑紧支撑权 \(W_\infty(\mathbf v/B)\)，支撑上两端的归一范数都处在固定正比例窗内。对任意正整数 \(M\) 及 \(\mathbf a\bmod M\)，有
\[
 \sum_{\substack{\mathbf v\in\mathbb Z^4\\Q(\mathbf v)=6\\\mathbf v\equiv\mathbf a\ (M)}}W_\infty(\mathbf v/B)
 =X\,\mathfrak J_0(W_\infty)\prod_p\sigma_p(M,\mathbf a)
   +O_{W_\infty,\epsilon}(X^{3/4+\epsilon}M^\epsilon),\tag{1}
\]
其中 \(b_p=v_p(M)\)，\(\sigma_p(M,\mathbf a)=\lim_{k\to\infty}p^{-3k}\#\{\mathbf v\bmod p^k:Q(\mathbf v)\equiv6\bmod p^k,\ \mathbf v\equiv\mathbf a\bmod p^{b_p}\}\)。对有正局部密度的单行，因子积为 \(\asymp M^{-3}\)，所以相对渐近一致到 \(M\le X^{1/12-\kappa}\)，任意固定 \(\kappa>0\)。也可加和任意相容类集合，坏类可直接去掉。光滑权可复取固定的上下逼近，给固定独立角扇区的同范围一致 \(o(X/M^3)\) 渐近。

实际角定义 \(\theta_0=\arg(x+2iy),\ \theta_6=\arg(z+i\sqrt2w)\)。对 \(W_\infty=R_0(x^2+4y^2)R_6(z^2+2w^2)u(\theta_0)v(\theta_6)\)，换两份极坐标给
\[
  \mathfrak J_0(W_\infty)=\frac1{8\sqrt2}\int R_0(s)R_6(s)\,ds\int u(\theta)\,d\theta\int v(\varphi)\,d\varphi .\tag{2}
\]
精确实层 \(6/X\) 把 \(R_6(s)\) 改成 \(R_6(s+6/X)\)，差为 \(O_W(X^{-1})\)。因此全角下任一非零傅里叶模式的主项消失，包括相同频率的两角之差。这里的两角频率在真实范数格点上。素性另行处理。

### δ 法的增长模误差

套 Heath-Brown 定理 1 的 δ 恒等式，参数取 \(B\)。对每个 δ 模 \(d\)，限制 \(\mathbf v\equiv\mathbf a\pmod M\) 后按 \(dM\) 分格做 Poisson。外系数是 \(c_B B^{-2}(dM)^{-4}\)，算术和可写为
\[
 S_{d,M,\mathbf a}(\mathbf c)=e_{dM}(\mathbf c\cdot\mathbf a)
 \sum_{h\bmod d}^{*}\sum_{\mathbf y\bmod d}
 e_d\{h(Q(\mathbf a+M\mathbf y)-6)+\mathbf c\cdot\mathbf y\}.
\]
令 \(g=(d,M)\)。平移任一坐标 \(\mathbf y\mapsto\mathbf y+(d/g)\mathbf e_j\) 保持二次项，故 \(g\mid c_j\) 是算术和非零的必要条件。分 \(d=sr\)，其中 \(s\) 的所有素数整除 \(2M\)，\((r,2M)=1\)。对于 \(r\) 段，\(M\) 可逆，完成四个平方后有两个指标的 Kloosterman 和。二次高斯因子的单次符号总共是四次幂，剩下固定判别符号。Kloosterman 的首指标等价于乘单位的 6，故 Weil 界给 \(O(\tau(r)r^{5/2})\)，即使 \(3\mid r\) 也只多固定常数。对于 \(s\) 段，单维完整高斯和的模平方 \(\le s(2A,s)\)，其中二次系数 \(A=h M^2 Q_{jj}\)。因此
\[
 |S_{d,M,\mathbf a}(\mathbf c)|\ll s^3(s,M^2)^2\tau(r)r^{5/2} .\tag{3}
\]
在 \(2\) 的有界额外指数只产生绝对常数。式 (3) 对 \(\mathbf a\) 和 \(\mathbf c\) 一致。CRT 拆分乘单位相位不影响上述根和高斯界。

振荡积分是 \(B^4 I(d/B,B\mathbf c/(Md))\)。HB 引理 18、22 的相位估计可在 \(G=Q-6/B^2\) 上用，固定支撑内梯度有下界、Hessian 固定非退化，常数不变。把 \(0<|\mathbf c|\) 截到 \(MB^\nu\)。引理 22 给 \(\ll B^{3+O(\nu)}Md/|\mathbf c|\)，而 \(\sum_{0<|\mathbf c|\le MB^\nu,\ g\mid\mathbf c}|\mathbf c|^{-1}\ll M^3B^{3\nu}/g^4\)。因 \((s,M^2)^2\le g^4\)，算术和的坏模损失被频率稀疏抵消。此时
\[
 \sum_{d\ll B}d^{-3}\sup_{\mathbf c}|S_{d,M,\mathbf a}(\mathbf c)|/g^4
 \ll_\epsilon B^{1/2+\epsilon}\prod_{p\mid2M}(1-p^{-1/2})^{-1}
 \ll_\epsilon B^{1/2+\epsilon}M^\epsilon.
\]
在第一步先对 \(r\le B/s\) 求和。合入 \(B^{-2}M^{-4}\) 给 (1) 的非零频余项。引理 18 在大 \(\mathbf c\) 给 \(B^4(M/|\mathbf c|)^N\)。仍按 \(g\mid\mathbf c\) 求和，再用 \(\sum d^{-4}|S|/g^4\ll_\epsilon M^\epsilon\)，取足够大的固定 \(N\) 即可。这里 \(\nu\) 可任意小且固定。


HB 定理 4 印刷页 7 以 \(\sqrt m\) 为参数，在本题 \(m=6\) 固定时不能把该定理的误差直接当 \(X^{3/4+\epsilon}\)。印刷页 13 关于加固定进程的评注也不提供增长模一致性。Gorodnik–Nevo 定理 6.2，期刊页 152–153，给四维四元数约化范数、层为 \(h^2\)、固定模 \(\ell\) 的 \(O_{w,\ell,\epsilon}(h^{3/2+\epsilon})\)。该类四元数范数行列式平方类为平方，本题行列式是 8，不能把两者直接等同。[Gorodnik–Nevo 原文定理 6.2](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1275.pdf#page=27)

### 可直接用的局部量

对 \(p\ge5\)，置 \(\alpha_p=(-4/p)\)、\(\beta_p=(-8/p)\)。未约化的密度为 \(1-\alpha_p\beta_p/p^2\)。给定 \(q=x^2+4y^2\equiv a\pmod p\) 的格点模 \(p\) 数等于
\[
 [p-\alpha_p+p\alpha_p 1_{a=0}]
 [p-\beta_p+p\beta_p1_{a=-6}].\tag{4}
\]
再除以 \(p^3-\alpha_p\beta_p p\) 就是归一的单根几率。在 \(p=3\)，原零层有 21 个解，其中全零不能举到 9，其余均光滑，故未约化密度 \(20/27\)。奇素 \(p\mid M\) 的相容类都至少一坐标为单位，密度恰为 \(p^{-3b_p}\)。

在 \(p=2\) 必有 \(w\) 奇且 \(x,z\) 同奇偶。设 \(b\ge3\)，\(h=v_2(\nabla Q(\mathbf a))\)，\(x,z\) 奇时 \(h=1\)，偶时 \(h=2\)。当且仅当 \(Q(\mathbf a)\equiv6\pmod{2^{b+h}}\) 可提升，约化密度 \(2^{h-3b}\)。验证可写 \(Q(\mathbf a+2^b\mathbf u)\) 的泰勒展开，约去 \(2^{b+h}\) 后至少一个一次系数奇且二次项系数全偶。对 \(b=3\) 枚举四坐标 mod 8，\(h=1,2\) 的相容类分别有 \(128,32\) 个。故全密度 \(3/4\)，限制四坐标全奇时为 \(1/2\)。较小的 \(b\) 对模八相容细类求和即可。固定轮和其余素因子的比例始终有上下常数。

## 真素掩码下的双角上界

固定原轮、原物理窗、目标 \(n\) 及两条归一伴随 \(U,V\)。取 \(T=(\log X)^{B_0}\)，\(z_*=X^{.000006}\)。在 \(T\) 以下对 \(q,t,U,V,n-q,n-q+2\) 并实际根，\(T\) 上至 \(z_*\) 只筛右四根。对固定任意两角弧 \(I_0,I_6\)，原真素 \(q\)、\(X^{.036}\)-粗全分裂 \(P_4\) 的 \(t=q+6\) 库上，角框中表示对数满足
\[
 \#\{\mathrm{实际表示对落在} I_0\times I_6\}
 \ll |I_0||I_6|\,\mathcal C_n+O_{I_0,I_6}(X^{1-\delta}),\tag{5}
\]
这里可用任何进一步原真伴随掩码。固定角弧后，主项的上盖常数对弧长和位置一致。

对平方自由 \(d\) 的坏根乘积，(4) 给每根每素至多 \((p+1)^2\) 个四元余类，故 (1) 的误差合计 \(O_{W,\epsilon}(X^{3/4+\epsilon}d^{2+\epsilon})\)。用普通 Selberg 平方，半径取 \(X^{1/100}\)，总误差模至 \(X^{.02}\)，带固定次除数权误差仍有幂省。对坏根比例 \(g_p\)，每素 \(g_p\le8/p\)，将高筛分母乘归一 Euler 积后可解释为独立伯努利积小于半径的概率。\(\mathbb E\log D=\sum g_p\log p\le(8+o(1))\log z_*\)，比 \(.01\log X\) 小两个数量级，Markov 即给该概率的固定正下界。

模 \(p\nmid4200\) 的两个中心根分别比普通 \(1/p\) 多 \(\alpha_p/p\)、\(\beta_p/p\) 的一次项。其余实际坏根都为 \(1/p+O(p^{-2})\)，左右相碰只数一次。局部 Euler 比因此由两个固定非主二次字符的收敛和、以及 \(O(p^{-2})\) 支付，对所有 \(n\) 一致。得到的乘积与原 \(\mathcal C_n/X\) 在固定 \(\eta=.000006\) 下同阶。上盖角权可将原固定角框稍放大，每边积分至多该弧长的两倍。结合 (2) 得 (5)。若要从真实正库存删除小面积角区，可由有限矩形覆盖之，总代价受其角面积控制；例如排去对角线的足够窄固定带后仍能保留正库并用原真左转移。这给角度上盖和局部排除，尚无任意给定角框的真实素权正下界。

## 真素单边的 Titchmarsh 输入与中心特征

Fogels (1975) 的式 (1)、(2) 给两个固定二次域的理想类版本。取 \(K_1=\mathbb Q(i)\)、\(K=\mathbb Q(\sqrt{-2})\)、\(c_1=-6\)。条件 (4) 用 \(\mathfrak a_1=(1+2i)\) 的范数 5 及 \(c_0=3\) 即可。两判别式为 \(-4,-8\)，不落例外。它给正的范数表示加权平均 \(c X/\log X+O(X/(\log X)^{1+\delta_1})\)，按第二域的理想表示数重复。这里没有角权和伴随筛。Fuchs、Hsu、Rickards、Schindler、Stange 的定理 1.1 给移位二元型的真素点及本原性，允许的额外进程与 \(2D\) 互素。不能从该声明锁定模八双角。[Fogels 原文式 (1)–(4)](https://bibliotekanauki.pl/articles/1393585.pdf#page=2) · [移位二次型定理 1.1](https://arxiv.org/html/2504.20289#S1)

在所需 \(q\equiv5\pmod8\) 上，可由 Assing–Blomer–Li 定理 2.1 得零角显式渐近。令 \(R(t)=\#\{(z,w):z^2+2w^2=t\}=2\sum_{d\mid t}\chi_{-8}(d)\)。对 \(t=q+6\equiv3\pmod8\) 有 \(\chi_{-8}(t)=1\)。在 \(D=X^{1/2+\epsilon_0}\) 切双曲线。第一枚除数 \(d\le D\) 的固定根为 \(-6\bmod d\)，外部保留 \(q\equiv5\bmod8\)，将 \(d\) 细分至四个模八单位类，套定理 2.1。互补小除数 \(e<t/D\) 仍乘 \(\chi_{-8}(e)\)，其依赖的物理端点由通常最大端点 BV 支付。双方进程主项用 \(\sum_{(d,6)=1}\chi_{-8}(d)/\varphi(d)\) 的常数。这个级数由 \(d/\varphi(d)=\sum_{k\mid d}\mu^2(k)/\varphi(k)\) 及固定周期角色的有界部分和控制，截点达固定正幂时误差亦省幂。除真素幂后，固定比例物理窗 \(\mathcal I\) 上得到
\[
 \sum_{q\in\mathcal I,\ q\equiv5\ (8)}\Lambda(q)R(q+6)
 =A_6|\mathcal I|+O_A(X/(\log X)^A),\quad
 A_6=L(1,\chi_{-8})\prod_{p\mid6}(1-\chi_{-8}(p)/p)
 \prod_{p\nmid6}(1+\chi_{-8}(p)/(p(p-1)))>0 .\tag{6}
\]
因子总归一是两份双曲线、\(R(t)\) 的系数 2、\(1/\varphi(8)\)，乘积为 1。[Assing–Blomer–Li 定理 2.1，原文第 3–4 页](https://arxiv.org/pdf/2005.13915#page=3)

标准无有限射线相位的非零角谐波在 \(K=\mathbb Q(\sqrt{-2})\) 的无穷型是偶数，theta 新型的权为奇数，中心特征是奇的 \(\chi_K\)。有理 Dirichlet 扭曲只乘 \(\xi^2\)，无法去掉这项。Assing–Blomer–Li 定理 1.3 的证明 §7.2 引理 7.4 明限平凡 nebentypus，§9 命题 9.1 依赖其推论 7.7。Pitt 2013 原结果仅全模群，Pitt 1995 的相关输入是 \(\tau_3\) 与 cusp 移位卷积。故这些来源没有直接给标准偶角谐波的真素下界或抵消。[ABL 引理 7.4](https://arxiv.org/pdf/2005.13915#page=25) · [ABL 命题 9.1](https://arxiv.org/pdf/2005.13915#page=34) · [Pitt 2013 原论文](https://doi.org/10.1090/S0894-0347-2012-00750-4)

有一项该定理合法覆盖的真实角平衡。取 \(s=\sqrt{-2},\ g=1+s\)。模八有 \((\mathcal O_K/8)^\times=(\mathbb Z/8)^\times\times\langle g\rangle\)，其中 \(g^2=-1+2s\)、\(g^4=1+4s\)，阶 8，非平凡幂与有理子群无交。设 \(\eta(hg^j)=\chi_{-8}(h)\)。从奇正整数 \(k\) 构造 \(\eta(\beta)e^{ik\arg\beta}\) 的 Hecke 角色，\(\eta(-1)=-1\) 正好抵消单位。诱导的 CM 新型权 \(k+1\) 是偶数，中心角色 \(\chi_K\eta|_{\mathbb Q}=1\)。模八 Dirichlet 角色均二次，故为 \(t\equiv3\bmod8\) 做字符投影所用扭曲也保持平凡中心。在奇 \(t\equiv3\bmod8\) 上，\(\eta(\overline\beta)=\eta(\beta)\)，标准归一 Fourier 系数为 \(2\sum_{z,w>0,z^2+2w^2=t}\eta(z+ws)\cos(k\theta_6)\)。因而定理 1.3 确实给这一带有限射线符号的奇角矩 \(O_k(X^{1-\delta})\)。

奇余弦多项式可逼近在 \(\pi/2\) 消失的连续角权，可用偶延拓再作反周期延拓证明。对固定硬角弧，用仅保留真 \(q\) 根的维数一版本 (5) 付边界，得到该弧内 \(\eta=+1\) 与 \(\eta=-1\) 的表示数之差为 \(o(X/\log X)\)。这项平衡只在真 \(q\) 的无伴随掩码母列。它没有去掉有限射线符号，也没有保留左角模式。

### 纯二幂层的纸面改造

要直接处理上一段未覆盖的无符号偶角，可从 Booker–Milinovich–Ng 引理 2.4 重走 ABL 的三类和。以下仅对固定纯二幂层 \(N=2^a\)、固定二次中心特征 \(\xi=\chi_{-8}\)、固定非零移位 6。偶角 CM 新型及其模八二次扭曲都属于这一类。BMN 在拆加法模 \(c=c_1c_2\) 后的首系数含 \(\xi_{N_1/c_2}(a_1)\)，其中 \(N_1=(N,c)\)、\(c_2=((N/N_1)^\infty,c)\)。若 \(v_2(c)<a\)，全部二部进入 \(c_2\)，这个因子为空。若 \(v_2(c)\ge a\)，则 \(c_1=c\)、\(c_2=1\)，因子正是 \(\xi(a_1)\)。\(\pi^\vee\otimes\xi\simeq\pi\)，所以后一格转换后的系数仍是同一新型。该改造使用 BMN 一般中心特征的公式，ABL 原文定理的范围仍按原约定。[BMN 原文式 (2.4) 及推导，第 6–7 页](https://arxiv.org/pdf/1707.01576#page=6)

- **Type I。** 针对原本的奇 \(q\)，Vaughan 算术恒等式在各因子皆奇的支持上照用。若原长式为 \(rn+6\)，\(r\) 奇，可令 \(n\) 在奇类进程上，将 ABL 推论 7.6 用在物理模 \(2r\)。所有 Voronoi 模只含至多一个因子 2，已落在上述 \(a_1\) 独立格，故 §7 的同一估计成立。
- **Type III。** 在 ABL §8.1 中，\(8\mid c_1\) 的普通 \(S(A,B;c_1)\) 变为 \(S_\xi(A,B;c_1)=\sum_{b\bmod c_1}^*\xi(b)e_{c_1}(Ab+B\bar b)\)。把 \(\xi\) 展成固定八项加法 Fourier 后，得到 \(S(A+jc_1/8,B;c_1)\) 的有限组合。原 \(A=rklm+6\)，此步只改固定模内的移位项，奇部 gcd 完全保留，二部 gcd 至多增 8。有效 \(c_1\) 在 ABL 的截断后趋于无穷，且 \(c_1\ll\sqrt\Xi\)，故移位 \(6+jc_1/8\) 非零，原支持可用固定光滑小分区仍放入大小 \(\asymp\Xi\) 的窗。于是应用引理 7.2 的步骤不改指数。\(r\) 固定在奇支持，所需 \(klm\) 的奇性可用 \((1-e(klm/2))/2\)。若 \(c_1\) 奇，附加相位并入与它互素的 \(\gamma\)，至多多一因子 2。若 \(8\mid c_1\)，平移 \(b\mapsto b+c_1/2\) 在单位上给 \(\bar b\mapsto\bar b+c_1/2\)，\(\xi(b+c_1/2)/\xi(b)\) 是只依赖 \(v_2(c_1)\) 的常符号。故 \(e(klm/2)\) 只改整个扭 Kloosterman 的常相位，原 Type III 界保留。
- **Type II。** 原 \(m_1,m_2\) 支持在奇平方自由数上，Cauchy 后可放开另一变量的奇偶。沿 ABL §8.2 写 \(m_1=dm_3,m_2=dm_4\)。Jutila 模取原 \([N_1,D^2]\) 的倍数，并额外要求 \(8d\mid c\)，至多收紧一个常因子。因 \(m_3,m_4\) 奇，不改变与它们互素的条件。双 Voronoi 的中心因子乘为 \(\xi(-m_3m_4)\xi(b)^2\xi(1+\nu c/d)=\xi(-m_3m_4)\)。这与单位分子 \(b\)、内参数 \(\nu\) 无关。原 \(\nu\) 正交、Kloosterman 降约和谱上界继续使用，只是模数级多一个固定因子。

依上述处理，§9 所用的 Type I/II/III 余项都保持固定幂节省，模八投影所需的二次扭曲仍在同一纯二幂层类别。结合 (6) 与偶角 Weyl 谐波，可导出无伴随掩码下，真 \(q\equiv5\bmod8\) 的 \(t=q+6\) 表示角单边际渐近。标准全圆第 \(k\) 阶奇模式由 \(\beta\mapsto-\beta\) 精确消去，非零偶模式用上述改造。每固定弧的正主项为 \(A_6|I_6|/(2\pi)\) 乘窗口的对数积分。此段是对公开证明的纸面局部改造，尚需独立复核。左端 Gaussian 角再乘入会新增一条随真素 \(q\) 的 Hecke 系数，以上三类和都没有支付它。[ABL §7.2、§8.1–8.2、§9](https://arxiv.org/pdf/2005.13915#page=25)

本轮公开官仓 PR 搜索的近邻为 #7456 的可分解模固定根离散和 #7997 的有限域切片。未见该四元非零层增长模结果或 \(\sum\Lambda(q)\lambda^{(0)}_k(q)\lambda^{(6)}_\ell(q+6)\) 的真素双角结论。后者在两条实际伴随上再加掩码仍是独立输入。[公开 PR #7456](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7456) · [公开 PR #7997](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7997)
