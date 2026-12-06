# 固定差六的 256.a2 系数与行列式三

## 模八及未方免的模四门槛

\(E=256.a2\) 为 \(y^2=x^3+x^2-3x+1\)，CM 判别式 \(-8\)，奇素数均为好约化。记 \(A(m)=a_E(m)\)。奇分裂素 \(r\) 可写 \(r=x^2+2y^2\)，\(x\) 奇，故 \(A(r)=\pm2x\equiv2\bmod4\)。惯性素的迹为零。对奇平方自由 \(m>1\)，\(A(m)\) 因子分解，因此在恰有两枚异分裂因子时 \(A(m)\equiv4\bmod8\)，其余可能分别是惯性零、单素阶 2 或 6、或至少三阶的模八零。[LMFDB 256.a2](https://www.lmfdb.org/EllipticCurve/Q/256/a/2) · [Rubin–Silverberg 的 CM Frobenius 公式](https://arxiv.org/abs/0706.3711)

原行 \(q\equiv5\bmod6\) 保证 \((q,q+6)=1\)。加 \(q\equiv3\bmod8\) 得 \(q\equiv11\bmod24,\ t=q+6\equiv17\bmod24\)，故若 \(q,t\) 均平方自由，模八条件 \(A(qt)\equiv4\) 与双中心真素等价。若只保留二者平方自由和模八行，\((51,57)\) 是确切误收。两端共含 3，\(A(3)=-2, A(17)=-6,A(19)=-2\)，所以 \(A(51\cdot57)=(4-3)(-6)(-2)=12\)。这些有限迹由给定 Weierstrass 式逐素点数复核。

对任意奇 \(t\)，还有较精确的单边式
\[
 A(t)\equiv2\pmod4\quad\Longleftrightarrow\quad
 t=r u^2,\quad r\text{ 为分裂真素},\quad v_r(u)\text{ 为偶数} .\tag{1}
\]
惯性素奇次幂系数为零，其偶次幂系数奇。对于分裂素，递推 \(A(r^e)=A(r)A(r^{e-1})-rA(r^{e-2})\) 给每个偶次幂系数奇，并给 \(A(r^{2j+1})\equiv2(j+1)\pmod4\)，因为模四的递推多项式中只有 \(A(r)\) 的一次项可贡献。积上恰有一枚素数出现在奇指数，且该指数为 \(1\bmod4\)，就是 (1)。若原候选库已令 \(P^-(t)>X^\eta\)，(1) 的 \(u>1\) 部分至多 \(O(X^{1-\eta}+\sqrt X)\)。

也可量化完全没有粗度限制时的误收。固定比例真窗 \(\mathcal I\)，以
\[
 \mathfrak S_{\rm row}=\frac38\prod_{p\ge5}\frac{1-2/p}{(1-1/p)^2}
\]
记 \(q\equiv11\bmod24\) 的差六真素启发式单位。对这个同一真窗，真 \(q\) 且 (1) 以 \(u>1\) 误收的物理点数满足
\[
 \limsup_{X\to\infty}\frac{(\log X)^2}{|\mathcal I|}\#\{\text{真 }q\text{ 的误收}\}
 \le 8\mathfrak S_{\rm row}\left(\prod_{p\ge5}\left(1+\frac1{(p-2)(p+1)}\right)-1\right)
 <.946\mathfrak S_{\rm row}.\tag{2}
\]
于是若公开源能给未方免的 \(\#\{q\in\mathcal I:q\text{ 真素},\ q\equiv11\bmod24,\ A(q+6)\equiv2\bmod4\}\) 超过例如 \(.95\mathfrak S_{\rm row}|\mathcal I|/(\log X)^2\)，也足以推出该行固定差六的真素正量。命题 (2) 不要求先估模四时排除所有平方。

证明 (2) 时，\((u,6)=1\) 且 \(r\equiv17\bmod24\)。固定 \(u\) 后在 \(r\) 的一条物理进程上筛两真素 \(r, u^2r-6\)，进程长度 \(Y=|\mathcal I|/(24u^2)\)。每 \(p\ge5\) 的根数原为 2，\(p\mid u\) 时减到 1。Selberg 分母 \(G(R)\sim (\log R)^2/(2\mathfrak S(u))\)，其中 \(\mathfrak S(u)=24\mathfrak S_{\rm row}\prod_{p\mid u}(p-1)/(p-2)\)。该式从分母 Dirichlet 级数提出 \(\zeta(1+s)^2\) 得到。取平方权半径 \(Y^{1/2}/(\log Y)^C\)，起始根数误差用除数矩支付。故固定 \(u\) 的上价是
\[
 (8+o_u(1))\frac{\mathfrak S_{\rm row}|\mathcal I|}{u^2(\log X)^2}
    \prod_{p\mid u}\frac{p-1}{p-2} .
\]
为合法加总，先固定 \(U\) 处理 \(u\le U\)。对 \(U<u\le X^{1/4}\) 用较短半径 \(Y^{.4}\) 和筛点 \(Y^{.05}\) 的一致 Selberg 上盖，分母概率由 \(\mathbb E\log D\le(2+o(1))\log(Y^{.05})\) 与 Markov 给固定正下界。该上价仍为 \(O(\mathfrak S(u)Y/(\log Y)^2)\)，所有残差合计 \(O(X^{.8}(\log X)^{O(1)})\)。\(u>X^{1/4}\) 时只数 \(u^2\mid q+6\)，总数 \(O(X^{3/4}+\sqrt X)\)。让 \(U\to\infty\) 后用收敛的 Euler 积即得 (2)。以全部 \(n>20000\) 上盖素数积的对数尾，正尾恰 \(\tfrac13(1/19999+1/20000+1/20001)\)，用 \(e^z\le1/(1-z)\)；有限有理乘积向外核得整笔系数小于 .945596981。

## 公开稀疏分布的对象

- Serre 在《Divisibilité de certaines fonctions arithmétiques》§4 的结论允许固定整数模。它研究各整数系数的整体可除性，单素索引版本由 Frobenius 类决定。在本曲线上这两个边际都可直接由分裂因子分类重得，不能限制到固定差的两个索引。[Serre 原文 §4](https://www.numdam.org/item/SDPP_1974-1975__16_1_A15_0.pdf#page=14)
- Bellaïche–Soundararajan 定理 27，原文 §6，第 26 页，计所有平方自由的单索引 \(m\le X\) 上 \(a(m)\ne0\bmod p\)，模数是素数。他们定理 6 的 Frobenian 因子分类同样对一个自由整数。这里既要记录 \(\nu_2(A)=2\)，又将索引限制为 \(q(q+6)\) 或 \(q+6\) 且 \(q\) 真素。两项都不是该定理的量词。[原文定理 6](https://arxiv.org/pdf/1508.02095#page=6) · [原文定理 27](https://arxiv.org/pdf/1508.02095#page=26)
- Bhakta–Krishnamoorthy–Muneeswaran 定理 1，第 2 页，在已有给定 \(\omega(m)=M\) 的自由索引中计系数余类，还假定新型无 CM。单个素数索引上的 Chebotarev 可判出 \(A(r)\equiv2\bmod4\) 的分裂类。让索引等于 \(q+6\) 会改变计数对象。[原文定理 1](https://arxiv.org/pdf/2302.02725#page=2)
- ABL 定理 1.3 确适用平凡中心的权二 \(E\)，给 \(\sum\Lambda(q)A(q+6)/\sqrt{q+6}\) 的幂次抵消。模四测试需的是 \(\frac14\sum_{j=0}^3(-1)^j e(jA(q+6)/4)\) 在同一个真母列上的平均；线性估计不评价这些指数。例子 \(q=1787,2531,11027,13883\) 均为真素、两伴随 \(q+2,q+8\) 都实际为 \(P_2\)，且 \(t\) 平方自由并全分裂。四个 \(A(t)\) 分别为 \(12,-60,-216,120\)，全是高秩模四零。真假判断不能从正负线性权推出。公开官仓以 Hecke 系数模同余主题检索未见上述模四/模八同点项。[ABL 定理 1.3](https://arxiv.org/pdf/2005.13915#page=3)

本曲线的两个自由索引边际可以精确算。由 (1)，在所有 \(m\equiv17\bmod24\) 中计 \(A(m)\equiv2\bmod4\)，渐近为 \(\frac{\pi^2}{72}Y/\log Y\)（\(m\le Y\)）。固定 \(u\)，单素 \(r\equiv17\bmod24\) 的比例是 \(1/8\)，\(\sum_{(u,6)=1}u^{-2}=\pi^2/9\)，额外 \(r\mid u\) 只影响低阶。另一方面，模八递推的奇指数项仍只需 \(A(r)(-r)^j(j+1)\)，高次项含 \(A(r)^3\)。因此模八余 4 的主层是 \(m=rsu^2\)，两个分裂真素 \(r,s\) 的原指数各为 \(1\bmod4\)。剩下仅一个分裂真素的原指数为 \(3\bmod8\)，这类用 \(rv^2\) 中 \(r\mid v\) 上盖，总量 \(O(\sqrt Y)\)。在自由索引 \(m\equiv19\bmod24\) 上，两个分裂素的积有四个可行的有序类图样，乘各自的模 24 素数比例，得到 \(\frac{\pi^2}{144}Y\log\log Y/\log Y\) 的渐近。两式均可先固定 \(u\) 按进程素数定理求主项，再用素数或半素的通常上盖处理 \(u\le Y^{1/4}\) 的和式尾，较大 \(u\) 的平方整除尾为 \(O(Y^{3/4})\)。这精确给出自由索引的同轮参照量，固定差的薄索引中还要同时保留两个素因子的间距。

## 行列式分解与可删角集

两端用同一个 \(K=\mathbb Q(\sqrt{-2})\) 写 \(q=x^2+2y^2,\ t=z^2+2w^2\)。原行上 \(x,y,z\) 奇且 \(w\) 偶。置 \(a=(z+x)/2,\ b=(z-x)/2,\ u=w+y,\ v=w-y\)，则 \(uv+2ab=3\)。从 \(d=(u,b)\mid3\)、\(u=dU,b=dB\) 得 \(Uv+2Ba=3/d\)。记 \(M=U^2+2B^2,\ L=Ua-Bv\)。实际有
\[
 2M q=2L^2+(dM-3/d)^2,\qquad
 2M t=2L^2+(dM+3/d)^2 .\tag{3}
\]
固定 \((U,B,d)\) 后，\((a,v)=(a_0-U k,v_0+2B k)\) 是完整仿射格，\(L=L_0-M k\)。于是同点的两个中心在一条共参数二次族中。可能的零判别右项 \(d=1,M=3\) 强制 \(3\mid q\)，原行自动排除。式 (3) 给非常短的行参数化，固定行上同时真素仍要求两条真实二次值的相关。

换首行取差向量 \((b,v)\)。其公因子整除 3。对每个非零差向量，可选的和向量 \((a,u)\) 落在一条步长与约化差向量范数同阶的仿射格。对 \(0<\delta<1/2\)，\(x,y,z,w\ll\sqrt X\) 且圆周角距 \(|\arg(z+w\sqrt{-2})-\arg(x+y\sqrt{-2})|\le X^{-\delta}\) 的格点共有 \(O(X^{1-\delta})\)。取共轭和单位符号给其余对角带。

更一般，固定一个有理旋转 \(\rho=(A+B\sqrt{-2})/c\) 且 \(A^2+2B^2=c^2\)。将 \(c(z+w\sqrt{-2})\) 与 \((A+B\sqrt{-2})(x+y\sqrt{-2})\) 作差，范数层变为 \(6c^2\)，差向量在角带 \(X^{-\delta}\) 内的大小 \(O(c\sqrt X X^{-\delta})\)。其公因子整除 \(6c^2\)。按公因子及二维差向量层加总，得到每旋转 \(O_\epsilon(c^{2+\epsilon}X^{1-\delta})\)。每个 \(c\) 的旋转数 \(O_\epsilon(c^\epsilon)\) 来自二次域理想因子分解，故可同时排除全部 \(c\le X^\gamma\) 且 \(3\gamma<\delta\) 的窄带，合价 \(O_\epsilon(X^{1-\delta+3\gamma+\epsilon})\)。

原四因子库存可改取 \(q\equiv3\bmod8\)：固定右轮与原目标行经 CRT 合并，\(t\equiv1\) 仍给 \(\chi_{-8}(t)=1\)，分色反换中固定单位的颜色归一仍为 \(2^{1-j}\)。上述角带损失远低于其同一点低左库存 \(\gg\mathcal C_n\)。可以预先冻结排除低高度旋转窄带的右谓词，再接真陈左端，保留已得的两实际伴随条件。该结论排除了靠近这些特殊角关系的支撑，模八正量仍待证明。[原四因子证明](astra-central/marked-loss-1203/FixedNormBuchstabP4.md)
