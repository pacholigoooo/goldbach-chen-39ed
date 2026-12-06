# 固定原目标与真实伴随的二次 Möbius 粗筛估计

本稿推导粗筛上的有号估计，包括原始分母含一枚平方时的非零项。随后用真实的多素因子乘积，把一个双侧估计的剩余缩到 2 至 8 枚素因子。主力的有向版本可另把剩余缩至 2 至 6 枚，代价是对库存净差要求更高。[后续估计与所需库存比](Chen39RoughProductTail.md)

记 \(w=b+Wi,\ p=5w-2,\ v=5u-2,\ n=p+v,\ i+j=k(n)\)，固定相容轮 \(210\mid W\)，且 \(w,p\) 与 \(5W\) 均互素。沿用原窗 \(I_p=(X/2,X]\) 和两份非负的真实右库 \(B_{\pm,t}\)。每一点保留原中心排序、原对数权，以及 \(u,v+6,(v+8)/t\) 的真素性和真实最小伴随因子 \(t\)。令 \(L=\log X,\ J=1+\log L,\ Z=L^{40}\)，\(H=\prod_{\ell\le Z,\ell\nmid5W}\ell\)。\(G=\Lambda_2/\log^2\)，原左二次权是 \(\mu(w)G(w)\)。以下解析估计使用项目的 Dirichlet GRH。[二次权和 GRH 单字符公式的证明](Chen39QuadraticMobius.md) · [原库存的归一及标签](Chen39CompanionFibers.md)

## 真实粗筛上的结论

固定 \(0<\theta<1/3,\ s>2,\ a=\theta/s,\ z=X^a\)。记 \(I_z(p)=\mathbf1_{P^-(p)\ge z}\)，所有左权都有原窗指示。对足够小的固定 \(\eta,\kappa>0\)，任取 \(M\asymp X^{1-\eta}\) 个本轮的原目标组成 \(E\)。在 \(Z<t\le X^\kappa\) 的实际标签上，
\[
 \left|\sum_{i+j=k(n)} I_z(p)\mu(w)G(w)B_{\pm,t}(j)\right|
 \le \left(\frac{e^{-\gamma}}a[F(s)-f(s)]+o(1)\right)\mathcal Z_{B_{\pm,t}}(n)
        + e_{\pm,t}(n), \qquad
 \sum_{n\in E,t,\pm}e_{\pm,t}(n)=o(MX/L^4).                         \tag{1}
\]
\(e_{\pm,t}\ge0\)。\(F,f\) 是一维线性筛函数。固定 \(\theta\) 时可先取足够大的固定 \(s\)，使参考量的系数任意小。用已知恒等式，该系数也写成 \(2\rho(s-1)/\theta\)，其中 \(\rho\) 是 Dickman 函数。此时 \(p\) 本身通过实际素因子筛，\(w\) 在二次权上贡献真素与平方自由两素之差。[线性筛常数和实际 Rosser 支撑](Chen39RosserLeast.md)

设 \(S^\pm(p)=U_*(p)\sum_{d\mid p}\lambda_d^\pm\)，\(U_*\) 是 \(H\) 上偶秩 \(K=2\lceil(\log L)^2\rceil\) 的 Bonferroni 上权，高素块取 \((Z,z)\) 的 Rosser 权、水平 \(X^\theta\)。合并低除数与高除数为 \(e\) 后，系数绝对值至多 1，\(e\) 平方自由，\((e,W)=1,\ e\le X^{\theta+o(1)}\)。中间结论对 \(S^+\) 和 \(S^-\) 各自成立，
\[
 \sum_{n\in E,t}\left|\sum_{i+j=k(n)}S^\pm(p)\mu(w)G(w) B_t(j)\right|
       =o(MX/L^4).                                                    \tag{2}
\]

## 单一除数的完整有理谱

固定平方自由 \(e\mid p\)，令 \(c_m=-\gamma-\sum_\ell\log\ell/[\ell(\ell-1)]-\sum_{\ell\mid m}\log\ell/\ell\)。采用 \(e(x)=\exp(2\pi \mathrm i x)\) 的正向变换。左侧共同积分为 \(V(\beta)=\int_{5w-2\in I_p}e(\beta(w-b)/W)\,dw/\log^2w\)。有理主系数相对 \(dw\) 计量。记 \(x_j,y_j\) 为 \(w_i=0,p_i=0\bmod j\) 的根。模数互素分块后记本地原始子特征为 \(\chi_j(i)=e(a_j i/j)\)，它在此仅表示加法相位。

若 \(r\) 平方自由且 \((r,W)=1\)，设 \(g=(e,r),\ u=r/g\)，并写
\(E_{g,u}=\prod_{\ell\mid g}\chi_\ell(y_\ell)\prod_{\ell\mid u}\chi_\ell(x_\ell)\)。
则单除数的精确主系数为
\[
 \rho_e(a,r)=\frac{2(-1)^{\omega(u)} E_{g,u}}{\varphi(We)\varphi(u)}
                    (c_{We}-\log u).                                 \tag{3}
\]
逐整数类推导如下。合并两模后 \(m=W e u\)。单位类的原始密度是 \(2c_m/\varphi(m)\)。在 \(\ell\mid u\) 处排除 \(x_\ell\)，其相位和为 \(-\chi_\ell(x_\ell)\)。非单位类若与 \(m\) 的公因子恰是一枚素数 \(\ell\)，只余 \(w=\ell s'\)、\(s'\ne\ell\) 真素，密度为 \(2\log\ell/[\ell\varphi(m/\ell)]\)。指定这枚 \(\ell\mid u\) 后，将单位相位的负号翻转。方括号因而等于 \(c_m-\sum_{\ell\mid u}(1-1/\ell)\log\ell=c_{We}-\log u\)。这里 \(w>m\) 排除了两枚不同公因子的单点，基本窗口及下述实际解析模数均满足这一条件。

若 \(r=\ell^2 h,\ h\) 平方自由且 \((\ell,h)=1,\ (\ell,We)=(h,W)=1\)，令 \(g=(e,h),\ u=h/g\)。此时
\[
 \rho_e(a,r)=
 -\frac{2\log\ell\,(-1)^{\omega(u)}E_{g,u}\chi_{\ell^2}(x_{\ell^2})}
        {\ell(\ell-1)\varphi(We)\varphi(u)}.                          \tag{4}
\]
模 \(\ell^2\) 的单位类在原始相位上合计零。恰含一次 \(\ell\) 的类在 \(i\equiv x_\ell\bmod\ell\) 内排除 \(x_{\ell^2}\)，其相位和为 \(-\chi_{\ell^2}(x_{\ell^2})\)。此标记已用尽唯一许可的非单位素因子。若有两枚平方、出现三次方、\((r,W)>1\)，或 \(\ell^2\mid r,\ \ell\mid e\)，则某个非平凡相位在完整的提升纤维内合计为零。式 (3) 和 (4) 覆盖全部非零分母。整数复核直接生成每个同余类的密度，再按原始分子的 Ramanujan 和计算，独立与两式比较。[整数复核脚本](../tools/CheckChen39SiftedParity.py)

## 有理逼近与小弧上的幂次节省

给 \(\alpha=a/r+\beta,\ (a,r)=1\)。在 \(e\mid p_i\) 的唯一类写 \(i=i_e+eh'\)，\(h'\bmod u,\ u=r/(e,r)\)。这些 \(h'\) 给出模 \(m=Weu\) 的不同 \(w\) 类。先作乘法字符展开。对单位格集合 \(\mathcal H\)，字符正交与 Cauchy 给
\[
 \frac1{\varphi(m)}\sum_{\xi\bmod m}
 \left|\sum_{h'\in\mathcal H}e(ai/r)\overline{\xi(w_i)}\right|
 \le\sqrt{\#\mathcal H}\le\sqrt u .
\]
既有 Dirichlet 级数 \(P'_\xi+P_\xi^2-\sum_\ell(\log\ell)^2\xi(\ell)^2\ell^{-2s'}\) 在 GRH 下给**每字符**前缀误差 \(O_\epsilon(X^{1/2+\epsilon})\)，主字符剔除 \(2c_m x\) 后亦然。对公因子恰为素数 \(\ell\mid u,\ell\nmid We\) 的类，改写成 \(w=\ell s'\)。模 \(m/\ell\) 的 \(s'\) 类仍互异且既约，类数至多 \(u/\ell\)。素数对数权的 GRH 字符误差为 \(O_\epsilon((X/\ell)^{1/2}X^\epsilon)\)。删除 \(s'=\ell\) 仅付 \(O(L^2)\) 每枚 \(\ell\)。对 \(\ell\mid u\) 加总仍是 \(O_\epsilon(X^{1/2+\epsilon}\sqrt u\,X^{o(1)})\)。其他非单位公因子在本窗没有权。此论证对从窗的左端至任意内点的和一致。[GRH 下的二次素数矩与非单位进程](Chen39QuadraticMobius.md#不带右库的进程主项以及替代筛的零频)

部分求和加入 \(e(\beta i)/\log^2w\)，对全部筛除数的总误差为
\[
 O_\epsilon\!\big(X^{1/2+\theta+\epsilon+o(1)}\sqrt r(1+X|\beta|)\big).
\]
只用此界时，选 \(r\le X^{2/3},\ r|\beta|\le X^{-2/3}(1+o(1))\) 给 \(X^{5/6+\theta+\epsilon+o(1)}\)，可处理 \(\theta<1/6\)。直接将相位写进字符公式，可把这里的 \(1+X|\beta|\) 改成 \(\sqrt{1+X|\beta|}\)。

具体地，对单位格令 \(N=X\)，非单位格令 \(N=X/\ell\)，变元分别为 \(w\) 和 \(s'=w/\ell\)。在 \(w\) 坐标的整数端点间选半整数，再在两端各用宽至多 \(1/10\) 的光滑过渡，使全部实际整数上与原窗完全吻合。过渡相对 \(N\) 的宽度为 \(\asymp1/X\)。主积分在 \(w\) 坐标仅改变 \(O_W(1)\)，所有 \(e\) 的总费用至多 \(X^{\theta+o(1)}\)。对 \(\sigma'=1/2+\epsilon\) 线上去除 \(N^{\sigma'+it}\) 的 Mellin 变换，令 \(y=\log(w/X)\)，它是固定紧区间上 \(A(y)e(\beta X e^y/W)\) 的普通 Fourier 变换，相位还可含常数。幅度包含 \(e^{\sigma'y}/\log^2(Xe^y)\) 及两个端点的光滑过渡，\(\|A\|_\infty+\|A'\|_1\ll_W1,\ \|A''\|_1\ll_W X\)。记 \(B_0=1+X|\beta|\)。在 \(|t|\le C_W B_0\) 上，Plancherel 和 Cauchy 给变换的 \(L^1\) 范数 \(O_W(\sqrt{B_0})\)。在 \(C_W B_0<|t|\le X^{10}\) 上，总相位导数绝对值 \(\ge |t|/2\)，其二阶导数 \(\ll_W B_0\)，分部积分给 \(O_W(1/|t|)\)。在 \(|t|>X^{10}\) 对普通 Fourier 变换分部两次，得到 \(O_W((X+B_0^2)/t^2)\)。三段合计，即使带 \(\log^{C}(2m(2+|t|))\) 也仅为 \(O_{C,\epsilon,W}(X^\epsilon\sqrt{B_0})\)。

对每字符作 Mellin 反演、移线，只有上文已算的主字符留数。统一积分误差为 \(N^{1/2+O(\epsilon)}\sqrt{B_0}\)。非单位格另乘 \(2\log\ell\)，而其字符 Dirichlet 级数正是素数对数和 \(P_\xi\)。平滑过渡与整数吻合，去掉 \(s'=\ell\) 仍只付单点。再用上述不同类的字符正交及除数总数，左谱展开的统一余项成为
\[
 O_W\!\left(X^{1/2+\theta+O(\epsilon)+o(1)}
                       \sqrt{r(1+X|\beta|)}\right).
\]
取逼近阶 \(\lfloor\sqrt X\rfloor\)，即 \(r\le\sqrt X,\ r|\beta|\le1/\lfloor\sqrt X\rfloor\)，得到 \(X^{3/4+\theta+O(\epsilon)+o(1)}\)。此时 \(m=Weu\le X^{1/2+\theta+o(1)}<w\)。由 (3)、(4)，逐 \(e\) 粗界为 \(X^{o(1)}(e,r)/(er)\)。因 \(\sum_{e\le D}(e,r)/e\ll \tau(r)(1+\log D)\)，联合主系数 \(\ll X^{o(1)}/r\)。共同积分至多 \(O_W(L^{-2}\min(X,1/|\beta|))\)。故在 \(Q=X^\lambda\) 的主弧 \(|\alpha-a/r|\le Q/(rX), r\le Q\) 以外，整个左谱为 \(O_W(X^{1-\sigma})\)，其中固定 \(0<\sigma<\min(\lambda,1/4-\theta)\)。在规定主弧用规定分数，余项 \(O(X^{1/2+\theta+\lambda/2+O(\epsilon)+o(1)})\)。先选足够小的 \(\lambda,\epsilon\)，再取 \(\eta+\kappa<2\sigma,\ \kappa<\lambda/4,\ 2\lambda+\kappa<1\)。Bessel 给小弧与主弧余项的联合费用 \(O_W(MX^{1-\sigma+(\eta+\kappa)/2}\sqrt J)\)。

### 逐筛除数逼近给出三分之一的水平

在小弧上可对各 \(e\mid p_i\) 单独选分数。写 \(i=i_e+ej,\ N_e=X/e\)，对 \(\alpha e=A_e/q+\beta_e\) 选 \(q\le\sqrt{N_e},\ q|\beta_e|\le1/\lfloor\sqrt{N_e}\rfloor\)。此处相位是 \(e(\alpha e j)\)，Mellin 的相位长度成为 \(N_e|\beta_e|\)。单除数取各 \(j\bmod q\) 的不同类、作相同的字符正交后，前节误差至多
\[
  X^{1/2+\epsilon}\sqrt{q(1+N_e|\beta_e|)}
   \ll X^{3/4+\epsilon}e^{-1/4}.
\]
这里 \(e^{-1/4}\) 为筛除数 \(e\) 的负幂。真实模数 \(Weq\ll_W\sqrt{Xe}\) 小于 \(w\)。非单位格及整数端点的处理与前节相同。所有除数的总误差 \(\ll X^{3/4+3\theta/4+O(\epsilon)+o(1)}\)。

此时 \(p_i\) 对 \(e\) 的整除已经写入进程。若 \((q,We)>1\) 则主系数为零。其余情形用单位或一枚非单位素，再计算 (3)、(4) 的自然根，得到绝对值 \(\ll X^{o(1)}/(eq)\)。具体地，以 \(We\) 代固定轮、在变量 \(j\) 的自然根取相位，平方自由 \(q\) 的方括号是 \(c_{We}-\log q\)，单平方 \(\ell^2\) 的系数另含 \(\log\ell/[\ell(\ell-1)]\)。该进程取 \(dw\) 计量，振荡物理积分长至多 \(O_W(\min(X,e/|\beta_e|))\)。令 \(m=eq\)，则单 \(e\) 主项至多
\[
 X^{o(1)}\min\!\left(\frac Xm,\frac1{\|\alpha m\|}\right),\qquad
 m\le U=X^{(1+\theta)/2+o(1)} .
\]
对充分大的 \(X\)，\(q|\beta_e|<1/2\)，故 \(\|\alpha m\|=q|\beta_e|\)。零距离时取第一项。每个 \(m\) 最多出现 \(\tau(m)=X^{o(1)}\) 次。

对原小弧的同一个 \(\alpha\)，另取 \(Q<q_0\ll X/Q,\ |\alpha-A/q_0|\le1/q_0^2\) 的逼近。例如先用阶 \(\lceil X/Q\rceil\)，小分母因相应主弧已删而排除。原弧的固定轮比例可相应调整常数。对 \(m\le q_0/2\)，所有非零 \(m\) 与 0 的相位距离以及任意两相位的距离均至少 \(1/(2q_0)\)，故此段的倒距离和为 \(O(q_0\log(2q_0))\)。对 \(m\asymp M\ge q_0/4\)，分成长度至多 \(q_0/2\) 的块，块内同样分离，最靠近 0 的一点按 \(X/M\) 支付。合计至多
\[
 O\!\big((M/q_0+1)(X/M+q_0\log(2q_0))\big).
\]
所以所有 \(m\) 的主项和 \(\ll X^{o(1)}(U+q_0+X/q_0)\) 亦有固定幂省。大弧上仍使用同一规定分数，故 (3)、(4) 和后续补轮完全相同。综合可取
\(0<\sigma<\min(\lambda,(1-3\theta)/4)\) 并选足够小的 \(\epsilon\)。小弧逐除数工作，大弧不改变分母，由此将 (1)、(2) 的水平延至全部固定 \(\theta<1/3\)。

## 有平方分母时的 Gram 及物理补轮

对平方自由 \(r\)，先按 \(g=(e,r)\) 合并系数。分出 \(\varphi(r)^{-1}\) 后，各个根相位的系数 \(\ll_W L^2\)，因为 \(\sum_{d\le X}1/\varphi(d)\ll L\) 而 \(|c_{We}|+\log r\ll L\)。对 (4) 的平方自由部分同样分组。令 \(K_0=k(n)-k(n')\ne0\)。在各个 \(r\) 的原始分子求和后，再对 \(r\) 取绝对值。普通局部 Gram 因子可取
\[
  \frac{4}{(\ell-1)^2}
  \begin{cases}\ell,&\ell\mid K_0(5WK_0-2)(5WK_0+2),\\1,&\text{其余}.\end{cases}
\]
目标差积非零。平方标记另给 \((\log\ell)^2 |c_{\ell^2}(K_0)|/[\ell^2(\ell-1)^2]\ll(\log\ell)^2/\ell^2\)，这里 \(c_{\ell^2}(K_0)\) 表示 Ramanujan 和。该估计对角也成立。令 \(R=\exp((\log L)^3)\)。平方分母 \(\ell^2 h>R\) 必有 \(\ell>R^{1/4}\) 或 \(h>\sqrt R\)。大素因子超过 \(Z\) 时也在 \(\ell\) 与 \(h\) 处分开。因此剪去 \(r>R\) 或 \(P^+(r)>Z\) 的非对角核至多
\[
 O_W\left(L^4 J^{O(1)}
 [\,e^{-c(\log L)^2}+(L+(\log Z)^2)/Z\,]\right)\ll_W L^{-32}.
\]
平方自由部分用 Rankin 指数 \(1/\log L\)，坏素超过 \(L^2\) 的只有 \(O(L)\) 枚。平方标记本身的尾由绝对收敛支付。对角为 \(L^{O(1)}\)。这些界在每个分母处再乘 \(1+\omega(r)\) 仍成立，把普通局部常数增至 8 即可。[平方自由部分的逐分母 Gram 界](normal-sol/39ed-原光滑高壳的补弧与增长双根轮.md)

对 \((t,r)=1\)，实际右库位于单一 \(j\bmod t\)，在长度 \(O_W(X/t)\) 上用加法大筛，联合范数 \(\ll_W XJ\)。对 \(t\mid r\)，先将带测试相位的 Gram 范数平方对 \(t\) 求和，每个 \(r\) 至多出现 \(\omega(r)\) 次，再与普通大筛和 \(\sum_t\|B_t\|_2^2\ll_W XJ\) 配对。上述非对角界开方给 \(ML^{-16}\)，对角给 \(L^{O(1)}\sqrt M\)。共同积分的 \(L^1\) 范数 \(\ll_W1/L\)。这两步保留每个 \(n,t\) 各自的测试系数。[逐标签分配相交分母的证明](review-astra/逐伴随测试与两轮双根库存复核.md)

留下 \(r\le R,\ P^+(r)\le Z\)。共同连续核换为 \(W\sum_{p_i\in I_p}e(\beta i)/\log^2 w_i\)，差 \(\ll_W (1+X|\beta|)/L^2\)。把每个 \(\beta\) 区间延至一个周期，离开原弧的离散核 \(L^2\) 范数 \(\ll_W\sqrt{rX/Q}/L^2\)。频率数 \(\le R^2=X^{o(1)}\)，故逐标签支付这两项时，\(Q=X^\lambda\) 的固定幂余量足够。整周期反演仍在实际 \(i=k(n)-j\) 取值。

此后在整数上补齐 \(r\mid H^2\)。平方自由部分仍用原两根绝对乘积。无限制的 \(\log r\ll Z\) 可吸收到固定对数幂。单个平方标记在取完其分子和后，绝对值 \(\ll\log\ell\,\mathbf1_{\ell\mid w_i}\)。这些标记在同一整数上加总 \(\ll\log w_i\)。取 \(\nu=1/\log Z\)，\(\ell^{2\nu}\le e^2\)，而 \(R^{-\nu}=\exp(-(\log L)^2/40)\)。剩余局部因子在坏素上至多常数、好素乘积为 \(J^{O(1)}\)。用 \(\sum_i C^{\omega(w_i p_i)}\ll_W XL^{O_C(1)}\) 及标签物理支撑不交，逐目标的补轮费用为 \(O_{A,W}(X/L^A)\)，任意固定 \(A\)。[物理补弧与整数矩](normal-sol/39ed-原光滑高壳的补弧与增长双根轮.md#延回实际整数窗)

## 反演和真实粗筛

完成轮后，在同一 \(i\) 上的精确代数模型等于
\[
 \frac{2W}{\varphi(W)}\frac H{\varphi(H)}
 \frac{\mathbf1_{I_p}U_*(p_i)}{\log^2w_i}
 \begin{cases}
 \sum_d\lambda_d\,c_{WdH}/\varphi(d),&(w_i,H^2)=1,\\
 \log\ell\sum_d\lambda_d/\varphi(d),&(w_i,H^2)=\ell\ \text{为一枚素数},\\
 0,&\text{其余}.
 \end{cases}                                                       \tag{5}
\]
可直接对每个 \(e=g_*d\) 作有限群反演。筛条件给 \(g_*\mid p_i\)，高除数 \(d\) 与 \(H\) 互素。若公因子恰为 \(\ell\)，合并模 \(N=WH^2d\) 满足 \(\varphi(N)/[\ell\varphi(N/\ell)]=1\)。这样得到中行系数。此处只在有限群上延展并反演 (3)、(4) 的代数式，GRH 误差所用的模数始终受上节的小幂界限制。特别地，这里没有对巨大模 \(N\) 调用素数分布定理。

恢复真实低筛指示，所付的物理误差用 \(2^{-K}\sum_{p\ll X}4^{\omega(p)}\) 控制，任意固定对数幂均可吸收。\(H/\varphi(H)\ll\log Z,\ |c_{WH}|\ll_W\log Z\)，而高块的带号线性筛积满足 \(|\sum_d\lambda_d/\varphi(d)|\ll\log Z/L\)。对 \(c_{WdH}-c_{WH}\) 的修正可取绝对，使用
\(\sum_{d\le X^\theta} \varphi(d)^{-1}\sum_{\ell\mid d,\ell>Z}\log\ell/\ell\ll L(1+\log Z)/Z\)。
因此替换后的逐整数模型一致为 \(O_W(J^{O(1)}/L^3)\)。实际两库各有 \(\|B\|_1\ll_W XJ/L^2\)，故模型在每目标的绝对费用为 \(o(X/L^4)\)。结合全部谱误差即得 (2)。

为证明 (1)，先以 \(U_*\) 乘真实高块指示，低块替换仍由同一整数矩支付。此量逐点介于 \(S^-,S^+\) 之间。取两者中点，用 (2) 后，其偏差受 \(\tfrac12\sum B_t|\mu(w)|G(w)(S^+-S^-)\) 控制。对 \(w>1\) 有准确恒等式 \(|\mu(w)|G(w)=\mu(w)G(w)+2\mathbf1_{w\ {\rm prime}}\)。第一项再用 (2)，第二项使用以真素 \(w\) 为母列、在 \(p\) 上筛的原 Rosser 上下模型，得系数 \(e^{-\gamma}(F-f)/a\)。这一步对两份原库各自使用非负性。[互换两根后的逐标签 Rosser 谱](Chen39CompanionFibers.md) · [真素指示的除数证明](Chen39QuadraticMobius.lean#L156)

## 回到真素 \(p\) 还缺的估计

每个真实 \(p\in I_p\) 为素数时均通过 \(I_z\)。逐点有 \(I_z=\mathbf1_{p\ {\rm prime}}+\mathbf1_{p\ {\rm composite},\,P^-(p)\ge z}\)。因此 (1) 把真素 \(p\) 条件下的原有号左贡献，转成符号相反的粗合数 \(p\) 贡献，加上可调小的参考误差。对 \(U_t=\sum \mathbf1_{p\ {\rm prime}} H_t(j)G(w)\mu(wv)\)，在原两臂乘相应的 \(\mu(v)\)，并用已证的公因子费用，即得到同一转移。要推出 39ed，还需对这个粗合数贡献和原 \(V_+-V_-\) 的净差给出足量的联合单侧界。[原题所需的净差及常数](Chen39QuadraticMobius.md#有供给的非负权与明确容差)

取 \(\theta=6/25,\ a=1/25,\ s=6\)。由 \(u\rho(u)=\int_{u-1}^u\rho(v)\,dv\) 及单调性，在等距网格上向下、向上积分，用确定方向的整数取整得
\[
 \frac{44280668491}{125000000000000}
 \le \rho(5)\le\frac{14208180527}{40000000000000}.
\]
具体地，步长 \(1/N\) 时，\(k\rho(k/N)\le\sum_{j=k-N}^{k-1}\rho(j/N)\)，而 \((k-1)\rho(k/N)\ge\sum_{j=k-N+1}^{k-1}\rho(j/N)\)。从 \([0,1]\) 全为 1 起算。如此 (1) 的主系数严格小于 .003，能用固定余量吸收 \(o(1)\)。原有的 \(V_{\pm,t}\ge .14655\mathcal Z_{B_{\pm,t}}-e_{\pm,t}\) 把两臂的粗筛误差换算为至多 \(.021(V_{+,t}+V_{-,t})\) 加联合可和误差。[独立核出的 \(V\) 下界](review-astra/二次莫比乌斯小素标签与两支单侧界.md) · [网格整数证书](../tools/CheckChen39SiftedParity.py)

## 把 17 枚及以上素因子的真实粗合数计入误差

以下参数另选 \(a=83/2000,\ \theta=6a=.249,\ s=6\)，并记 \(b=241/1000,\ d_0=89/10000,\ \Delta=b-4a\)。在 \(p\le X,\ P^-(p)\ge X^a\) 上，若有平方因子，则逐目标、合计全部实际伴随的费用为 \(O_W(L^2(X^{1-a}+\sqrt X))\)。这是对素数 \(\ell\ge X^a,\ \ell^2\mid p\) 计数，利用 \(B_\pm\ll L^2,\ |\mu(w)|G(w)\le1\)。以下可取真实平方自由 \(p\)。

若 \(p\) 有 \(h\ge17\) 枚素因子，令 \(y_i=\log \ell_i/L\)。\(\sum_i y_i\le1,\ y_i\ge a\)。在每个四元子集 \(I\) 的除数上取权 \(\alpha_I=(b-\sum_{i\in I}y_i)_+/\Delta\)。于是
\[
 \sum_{\#I=4}\alpha_I\ \ge\
 \binom h4\,\frac{b-4/h}{\Delta}
 \ \ge\ K_0:=\binom{17}{4}\frac{b-4/17}{\Delta}>0.                 \tag{6}
\]
这里用了每枚素数恰出现 \(\binom{h-1}{3}\) 次。令 \(P(p)\) 为全部这样的四素除数权之和，求和只看标记素数 \(\ge X^a\)，且其积 \(m\le X^b\)。每个系数介于 0 与 1。

另取 \(p\) 上的低 Brun 和高 Rosser 上筛 \(S_0^+(p)\)，高块水平 \(X^{d_0}\)、筛限 \(X^{d_0/3}\)，标记素数全在其筛限之上。在真实 \(X^a\) 粗点上 \(S_0^+\ge1\)，在全体整数上 \(P S_0^+\ge0\)。故高因子数部分的无号质量由 \(\sum B_t|\mu(w)|G(w)P(p)S_0^+(p)/K_0\) 逐点支配。使用 \(|\mu|G=\mu G+2\mathbf1_{w\ {\rm prime}}\)。

对其中的 \(\mu G\) 项重复 (2)。合并后的高除数含恰好四枚标记，每个除数只对应一种拆分，支撑 \(m d\le X^{b+d_0}=X^{.2499}\)，系数绝对值至多 1。式 (3)、(4)、各弧与 Gram 仅用这两个条件。式 (5) 所需的高块带号和可分为四标记调和质量 \(\sum_m\alpha_m/\varphi(m)=O_{a,b}(1)\) 乘 Rosser 带号积 \(O_{d_0,W}(\log Z/L)\)，因为标记素数与其余高筛素数不交。加权 \(c_{WHd}\) 的尾照原证明取绝对。这给每臂、每标签联合可和的 \(o(MX/L^4)\)。

对真素 \(w\) 项，反向真素母列的短筛谱允许把整个 \(md\) 放入第一模，因 \(b+d_0<1/3\)，在全部原 II 型边上有固定幂余量。低轮后 \(m\) 的条件密度是 \(1/\varphi(m)\)，剩余筛限在深度 3 的上筛系数是 \(2/d_0\)。这里 \(W/\varphi(W)=5W/\varphi(5W)\)，而互换 \(w,p\) 取对数的归一误差为 \(O_W(1/L)\)。由素倒数和渐近、四枚严格互异以及固定的紧单纯形，
\[
 \sum_m\frac{\alpha_m}{\varphi(m)}
 = I_4+o(1),\qquad
 I_4=\frac1{4!}\int_{\substack{y_i\ge a\\\sum_{i=1}^4 y_i\le b}}
          \frac{b-\sum_i y_i}{\Delta}\prod_{i=1}^4\frac{dy_i}{y_i}.
\]
平方对角费用 \(o(1)\)，因为每枚标记素数都超过 \(X^a\)。乘回两倍真素及 (6) 的倒数后，高因子数部分每臂至多 \((4I_4/(d_0K_0)+o(1))\mathcal Z_{B_t}+e_t\)。这一估计保留真实右库和 \(n,t\)，对原有号项以绝对值付费。[任意短联合系数与同一真实标签](Chen39QuadraticMobius.md#对同一个实际伴随给出显式上系数)

整数证书用 192 格严格上算 \(I_4\)。换元 \(x_i=(y_i-a)/\Delta\)，四个递减因子 \((1+\Delta x_i/a)^{-1}\) 在每个小格取左端点并向上取整，余下的 \((1-\sum x_i)_+\) 在该格精确积分。若网格下标之和为 \(j\)，该积分为
\[
 \frac{1}{5!N^5}\sum_{s=0}^4(-1)^s\binom4s(N-j-s)_+^5 .
\]
按下标和卷积即可全用整数。原粗筛费用 \(2\rho(5)/(6a)\) 向上取百万分位得 2854，四素除数上界的费用向上取百万分位得 3590，二者之和直接向上取百万分位为 6443。取固定余量后，总费用小于 \(.0065\mathcal Z_{B_t}+e_t\)。[余类、Dickman 与四维积分的有理证书](../tools/CheckChen39SiftedParity.py)

具体记 \(Q_t\) 为 \(p\) 平方自由、\(P^-(p)\ge X^{83/2000}\)、含 **2 至 16** 枚素因子时的 \(\sum H_t(j)\mu(v)\mu(w)G(w)\)。含任何数量素因子的公共碰根在真 \(p\) 部分依原公因子费用处理。对每个实际标签 \(Z<t\le X^\kappa\) 将两臂的误差相加，取 \(V_t=V_{+,t}+V_{-,t}\)，得到
\[
 |U_t+Q_t|\le .045\,V_t+e_t,\qquad \sum_{n\in E,t}e_t(n)=o(MX/L^4).       \tag{7}
\]
确实 \(.0065<.045\cdot .14655\)。于是同一标签若能给 \(V_{+,t}\ge1.10V_{-,t}\)、\(Q_t\le V_t/500\)，则原真素左净差至少为 \(13V_t/42000-e_t/2\)。也可以对全部保留标签相加后验证两项条件。若只选部分，仍需支付其他真实标签的净负额。式 (7) 已计入全部含至少 17 枚因子的粗合数。2 至 16 枚因子的有号剩余、原两库的净差和足够目标上的库存仍待证明。

### 三分之一水平可将剩余缩到 2 至 12 枚

用逐除数逼近允许的水平，另选 \(a=113/2000,\ \theta=333/1000,\ b=317/1000,\ d_0=161/10000\)。两次使用的最高指数分别为 \(.333\) 和 \(b+d_0=.3331<1/3\)。四素标记仍与高筛素数不交。真素 \(w\) 的标记谱可把整个除数放在长边第一模，因为离 \(1/3\) 有固定余量。\(\mu G\) 的标记谱使用本稿逐除数逼近。把 (6) 的 \(17\) 改为 \(13\)。现在 \(b>4/13\)，故全部 \(h\ge13\) 的粗合数均有正的逐点支付下界。

此时 \(s=\theta/a\) 非整数，\(\rho(s-1)\) 用左侧网点的上界和右侧网点的下界夹住。8192 等分的 Dickman 积分及 192 格的四维调和积分给两项费用的百万分位上界 2857、3374，直接对费用之和向上取整为 6231。两项相加可取固定上界 \(.0063\mathcal Z_{B_t}\)。记 \(Q^{(12)}_t\) 为 \(p\) 平方自由、\(P^-(p)\ge X^{113/2000}\)、\(2\le\omega(p)\le12\) 时的 \(\sum H_t\mu(v)\mu(w)G(w)\)。于是
\[
 |U_t+Q^{(12)}_t|\le .043\,V_t+e_t,\qquad
                      \sum_{n\in E,t}e_t(n)=o(MX/L^4),               \tag{8}
\]
因为 \(.0063<.043\cdot .14655\)。在 \(V_{+,t}\ge1.1V_{-,t}\) 时，足以控制 \(Q^{(12)}_t\le .004 V_t\)，仍给 \(13V_t/42000-e_t/2\) 的真实净差。此处的标签、误差次序和未选负标签的费用与 (7) 相同。[有理数复算](../tools/CheckChen39SiftedParity.py) · [四元子集逐因子双重计数](Chen39SiftedParity.lean#L89)

独立复核也给出 \(3\theta+\tau<1\) 时式 (1)、(2) 在 \(t\ll_W X^\tau\) 上的版本，包括 \(\theta<1/6\) 时全部真实伴随。式 (7)、(8) 引用的 \(V_t\) 下界另有自己的标签范围 \(Z<t\le X^\kappa\)。[逐除数主系数与标签范围复核](review-astra/二次奇偶粗筛的平方分母与全伴随复核.md)

在 \(X=10^{70}\) 还核验了两组同目标的实际整数。每组均使用原正、负中心和真实伴随 661，两边的 \(w=(p+2)/5\) 均为已认证真素。一组的正侧 \(p\) 有 13 枚不同素因子而负侧有两枚，另一组恰好相反。所有这些素因子均大于 \(X^{113/2000}\)。因此分层后单个剩余行在原整数上确能出现正负两种符号。此有限尺度的 661 低于 \(Z\)，用于核查原窗、符号与分层。[两批整数及逐因子验证](../tools/CheckChen39SiftedParity.py)
