# 39ed 的真实切换库存审计

记 \(l=\lfloor5X/6\rfloor\)、\(u=\lfloor7X/8\rfloor\)、\(J=(l,u]\)。切换变量 \(m=q+j\) 取 \(j=2,6\)，所以母库存保留精确乘积窗 \(l+j<m\le u+j\)。以下所有母量按因子元组计数。相同 \(m\) 的不同合式标签各支付一次。

## 加权 BV 适用于真实标签域

Heath-Brown–Li 引理 2 的输入是固定长度 \(k\) 的有重数素积、每个坐标各有独立区间，及乘积的总上端点 \(x\)。上下坐标端点可随 \(X\) 改变。对给定 \(A>0\) 和固定整数 \(s\ge1\)，存在 \(B=B(A,s)\) 使 \(M<x^{1/2}(\log x)^{-B}\) 的 \(\tau(M)^s\)-加权约化类最大误差和 \(\ll_{k,A,s}x(\log x)^{-A}\)，常数统一于坐标端点。约化类主项按与 \(M\) 互素的元组计，再除以 \(\varphi(M)\)。任一半开素数坐标区间可先取精确整数端点，成为该引理的闭整数区间。分别取 \(x=l+j,u+j\) 再相减，两个端点都与 \(X\) 同阶，因此任一固定 \(D=X^\theta\)、\(\theta<1/2\)，最终都在两次模数范围内。引理允许所有正模数，所以 \(M=1050d\) 的 \(5^2\) 保留。[HBL 引理 1–2](https://arxiv.org/pdf/1504.00533#page=10) · [Cai 引理 3](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=4)

**真实库存也有任意固定对数节省。** 设每个真素因子至少为 \(Y=X^\lambda\)，\(\lambda>0\) 固定。除精确乘积窗之外，假设标签域由有限个固定非零系数向量的仿射测试确定，允许阈值随 \(X\) 移动。在 \(t_i=\log p_i/\log X\) 坐标以 \(h=(\log X)^{-Q}\) 划分不交半开箱。取整箱在域内的库存 \(T_-\) 和所有可能相交整箱的库存 \(T_+\)，每箱仍和精确乘积窗取交。真库存 \(T\) 满足 \(T_-\subseteq T\subseteq T_+\)，两箱并各有 \(O_k((\log X)^{Qk})\) 项。

对一个边界箱，箱内任一点距某个切分平面的仿射值至多 \(C h\)。固定该平面一个非零系数以外的 \(k-1\) 个整数坐标，积为 \(P\)。边界将剩余坐标限制在乘法宽度 \(\exp(O(h\log X))\) 的区间，并且该坐标至多 \(X/P\)。若切片有整数点，则 \(X/P\ge Y\)。所以这一坐标的整数候选至多
\[
 O(h\log X\cdot X/P)+1=O(h\log X\cdot X/P)
\]
对充分大的 \(X\) 成立。对其余坐标用整数调和和即可得到 \(|T_+\setminus T_-|\ll_k hX(1+\log X)^k\)，隐含常数还可依赖有限个仿射测试。这一步同样覆盖碰等号、坐标重复或指定顺序，无需短区间素数定理。总积的两个物理端点始终按整数截断，保留在每个箱内。

写 \(E_T(M,b)=T(M,b)-T_{\rm unit}(M)/\varphi(M)\)。约化类计数和单位计数均随库存单调，故逐类有
\[
 |E_T(M,b)|\le \max\bigl(|E_{T_-}(M,b)|,|E_{T_+}(M,b)|\bigr)
       +\frac{|T_+\setminus T_-|}{\varphi(M)}.
\]
上侧比较 \(T_+(M,b)\) 和 \((T_-)_{\rm unit}(M)\)，下侧交换两者。以 \(1/\varphi(M)\le\tau(M)/M\) 和 \(\tau(M)^{s+1}\le\tau_{2^{s+1}}(M)\) 得 \(\sum_{M\le D}\tau(M)^s/\varphi(M)\ll_s(1+\log D)^{2^{s+1}}\)。先取 \(Q>A+k+2^{s+1}\)，再对每箱用指数 \(A'>A+Qk\) 的 HBL 引理。相加即得真库存的 \(O_{A,k,s,\theta}(X/(\log X)^A)\) 加权误差，常数还允许依赖固定切分方向和 \(\lambda\)。这里用到了随 \(X\) 变细的箱。固定精度的箱只给固定精度的主量近似。

本题切分面来自大小次序、固定幂、乘积预算和双标签根号。比如 \(p_1p_2^2\le X\) 用 \(t_1+2t_2\le1\)，\(S'_8\) 的余素条件用 \(t_1+t_2+2t_3\ge1\)，宽 \(S'_{12}\) 用 \(t_2+t_4\le0.475-\varepsilon-2/13\)。用同一个窗口、同一批带标签元组应用上式。\(k\le199\) 和标签域数均固定，可以一并取足够大的阈值。[两个动态端点的 Lean 等价](Chen39CaiPhysicalPointwise.lean#L56) · [有限库存夹逼及不交箱余项](Chen39CaiBoxSqueeze.lean#L30)

## 最后一个素数与精确物理窗

固定前 \(k-1\) 个因子，积记 \(P>0\)。若最后一个因子还须落在 \((v,w]\)，它的精确个数为
\[
 \pi\bigl(\min(w,\lfloor(u+j)/P\rfloor)\bigr)
 -\pi\bigl(\max(v,\lfloor(l+j)/P\rfloor)\bigr),
\]
空区间取零。闭下界 \(r\ge v\) 可把 \(v\) 改成 \(v-1\)。按前缀求和得到任意固定长度的库存精确分解。计算上界时，可以在不交箱的并集里按每个前缀**只放开一次**最后坐标限制。若逐箱都放开再相加，同一个前缀可被重复支付原窗内的所有余素。[精确截断与分解](Chen39CaiLastFactor.lean#L19) · [不交箱合并](Chen39CaiLastFactor.lean#L113)

设 \(y=X/P\)。对给定 \(\sigma,\epsilon>0\)，充分大的 \(X\) 对所有整数 \(P>0,\ j\le6,\ y\ge X^\sigma\) 一致满足
\[
 \left|\left[\pi\left(\frac{u+j}{P}\right)-
           \pi\left(\frac{l+j}{P}\right)\right]\frac{\log y}{y}-\frac1{24}\right|\le\epsilon.
\]
采用普通 PNT 的两个固定比例端点，取 \(5/6\pm\delta\) 和 \(7/8\pm\delta\) 夹住整数窗。非空真库存的最后一素至少 \(X^\lambda\) 且乘积小于 \(X\)，所以 \(y\ge X^\lambda\)。可以把该端点误差归并到全部前缀。\(1/24=7/8-5/6\) 与 \(j\) 无关，等效单次母量为 \((1+o(1))|J|/[P\log(X/P)]\)。[精确蔡窗的 Lean 定理](Chen39CaiLastFactor.lean#L219) · [普通 PNT 输入](../Chen39SwitchedPrimeInterval.lean#L48)

对于母量极限，可以另用固定精度网格。记 \(t_k^*=1-\sum_{i<k}t_i\)。物理窗内的实际最后坐标与 \(t_k^*\) 相差 \(O(1/\log X)\)。在离标签投影边界有固定正距离的前缀上，各仿射测试对整段物理末素窗有同一真假值。共同密度是 \(1/[t_1\cdots t_{k-1}t_k^*]\)。用各坐标 \(\sum_{X^a<p\le X^b}1/p\to\log(b/a)\) 和有限乘积得到矩形的极限，再取黎曼积分。厚度趋零的投影边缘主量也趋零，因为所有留下的 \(t_i\) 和 \(t_k^*\) 均可限制在 \([\lambda/2,1]\)，且真正的投影切分面具有零体积。总积在极限超平面上的恒等条件已由物理窗支付。若把最后坐标在边缘放开作上界，只对合并后的前缀使用一次上述 PNT。固定端点恰好落在素数的情况也可直接删 \(O_k(X^{1-\lambda})\) 个带标签整数。[一维及矩形 Mertens 极限](../Chen39SwitchedPrimeBands.lean#L34)

## \(q+2\) 的切换项

设 \(a=1/13\)、\(b=1/8.4\)、\(c=1/3.145\)、\(d_*=1/3.81\)，并令 \(E=0.475-\varepsilon-2a\)。

| 项 | 真库存与标签 | 按 \((u-l)/\log X\) 归一的母量 |
| --- | --- | --- |
| \(S_7\) | 两个原标签和唯一余素。\(a+3c>1\) 排除第一标签之外还有三个大因子，二标积低于物理下端 | \(L_0<0.784\) |
| \(S'_8\) | 两个豁免标签和唯一余素。\(p_1p_2\le X^{(1+d_*)/2}\) 排除余数为 1，两个均过平方根的余因子会令 \(q+2\ge X\) | \(M_0<0.721\) |
| \(S_{11}\) | 四个升序标签及以 \(p_2\) 为筛界的未标余积。余因子另行排序 | \(I_{11}<0.0094\) |
| \(S'_{12}\) | 四个升序标签及同一个 \(p_2\)-粗余积。外包标记满足 \(p_2p_4\le X^E\)，包含较窄的 \(p_3p_4\le X^E\) | \(I_{12}<0.0528\) |

\(S'_8\) 的余素可小于第二标签，因此不能给整组三元组附加升序或统一除以 2。对于 \(S_7,S'_8\)，保留两个标签原域，放开末素的附加筛界一次即可得到上表积分。\(S_9,S_{10}\) 也使用真实三素积切换。它们的两个原标签均超过 \(X^{1/4}\)，不能将其标签积当作普通素数 BV 的模。两项保留向量筛倍率 \(F_0(2)F_0(5)\) 和点态两倍扣项，所以不列在本次四项 Selberg 替换中。[Cai 式 (4.20)–(4.26)](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=14) · [修正标签及数值证书](Chen39P11NumericalRedteam.md)

对 \(S_{11},S'_{12}\) 固定四标积 \(P\)。把未标余数按它自己的素因子依重数排序，长度至多 \(12-4\)。这样每个四标签及真实余积对应同一个矩阵元，四标签之间仍保留各自重数。令 \(x_-=(l+2)/P\)、\(x_+=(u+2)/P\)、\(v_\pm=\log x_\pm/\log p_2\)。两类标签分别有 \(P\le X^{4b}\) 与 \(P\le X^{E+2b}\)。所以 \(v_-\) 渐近下界分别为 \(4.4\) 和 \((1-E-2b)/b>3.7\)，而 \(v_+\le13\)。Cai 引理 4 在这个固定范围给出粗数前缀 \(\omega(v)x/\log p_2+O(x/\log^2p_2)\)。两端之差满足 \(v_+-v_-=O(1/\log X)\)，并且 \(\omega\) 由 \((v\omega(v))'=\omega(v-1)\) 在这里 Lipschitz。于是物理窗内的粗余数至多
\[
 \omega_{\max}\frac{u-l}{P\log p_2}+O\left(\frac{X}{P(\log X)^2}\right),
\]
其中两类可取 \(\omega_{\max}=0.5617,0.5644\)。四标签的 \(\sum1/P\) 有固定上界，因此误差归并后为 \(o(|J|/\log X)\)。这证明可用原积分倍数支付真实物理窗宽。只用上端点的粗数前缀会失去这个系数。\(S_{11}\) 的后两标签积分有升序产生的 \(\tfrac12\log^2(b/t_2)\)，\(S'_{12}\) 的后两标签分属 \([t_2,b]\) 与 \([b,E-t_2]\)，所以因子是 \(\log(b/t_2)\log((E-t_2)/b)\)，无 \(1/2\)。[Buchstab 前缀及常数](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=4) · [Cai 四标签积分](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=14)

## \(q+6\) 的四个尾项

取 \(m=q+6<X\)，各素因子（含重数）均 \(\ge X^{1/200}\)。故超过 11 的项恰分解为 \(12\le k\le199\) 的有限个库存。用弱升序排列全体因子，即使有平方因子，每个 \(m\) 也有唯一元组。可直接对这个排序域使用上面的真实库存 BV。也可以先删平方再用所有排列的权 \(1/k!\)。保留平方时每个 \(m\) 的排列数可少于 \(k!\)，因此直接用这个分数作为原库存的上界会低估。被删平方的原整数至多 \(\sum_{r\ge X^{1/200}}X/r^2\ll X^{1-1/200}\)。每个产品的标签数至多固定 \(199^{199}\)，故这笔误差低于主量尺度。右侧 \(q+2\) 的平方处理用同一方法和自己的粗界。四个 \(\Sigma_j\) 有各自的 \(q+2\) 筛界，点态每满足一项各扣一份。

主量在 \(\sum_{i=1}^k t_i=1\) 上有密度 \((\prod_i t_i)^{-1}\)。以任意 \(k-1\) 个坐标为参数得到的体积在变量排列下都相同，因为同一欧氏超平面的面积元与这些体积元相差同一个 \(\sqrt{k}\)。所以排序域积分等于整个域的 \(1/k!\)，这里重复坐标位于零体积边界。若最小坐标为 \(t\)，把其余坐标除以 \(1-t\)，密度及 Jacobian 合并为 \(dt/[t(1-t)]\) 乘新的排序积分。以 \(v\) 表示原下界 \(1/v\) 的倒数，再换元 \(z=(1-t)/t\)，得到
\[
 c_k(v)=\int_{k-1}^{v-1}c_{k-1}(z)\,\frac{dz}{z},\qquad c_1(v)=1\ (v\ge1).
\]
因此四个尾项的公共母量上限是 \((0.257+o(1))|J|/\log X\)。此前的整数复算从 \(k=12\) 到 \(199\) 重算了这条递推。[Cai 尾项公式](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=16) · [重算尾和](Chen39P11NumericalRedteam.md) · [已验证的有限产品重数上界](Chen39CaiProductStock.lean#L77)

## 同一主量与仍缺的 Lean 输入

\[
 V_0(n,Z)=\prod_{7<\ell\le Z}\left(1-\frac{\nu_\ell(n)-1}{\ell-1}\right)
 =V_6(n,Z)\prod_{7<\ell\le Z}(1-1/\ell)^{-1}.
\]

高筛半径记 \(H=X^h\)，第二截止为 \(B=X^\beta\le H\)。写 \(G_{\rm full}\) 为 HBL 的完整 Selberg 和，\(G_{\rm high}\) 排除 \(\ell\le Z\)。把完整和的低部限制放开得到 \(G_{\rm full}\le G_{\rm high}\prod_{\ell\le Z}(1+g(\ell))\)。取倒数后，低部乘积抵销完整密度里的同一低部因子，再乘真正的低上权模型 \(V_0(n,Z)(1+o(1)+O(e_K))\)。HBL 命题 2 因此给高主项 \((1+o(1))B_{\rm HBL}(1,h/\beta)\log^2 Z/(\log H\log B)\)。若第二界原本等于第一界，先把它降到固定略小的幂，再取常数的连续上界。对照共同尺度
\[
 \mathcal M=\frac{|J|}{\varphi(1050)\log X}V_0(n,Z)
       \frac{4e^{2\gamma}\log^2Z}{\log D_1\log D_2},
\]
若 \(D_i=X^{d_i}\)，每单位归一母量的 Selberg 倍率为 \(d_1d_2/[4h\beta\mathcal D(h/\beta)]\)，其中 \(\mathcal D(s)=\int_0^s\rho(t)(1-t/s)\,dt\)。四个改用 Selberg 的切换项统一可用 \(1.362\)，四尾倍率之和可用 \(0.424\)。平移没有引入额外的 \(X/|J|\) 因子。对数加权总式先用 \(\log q\le\log X\) 支付切换扣项，高筛系数保持原值，共同基线乘 \(\log X\)。\(\nu_\ell(n)\le6\) 给统一 \(\mathcal M\gg X/(\log X)^6\)，故所有上述绝对小量可归并。按已有保守证书，归一净值留 \(0.0106056\) 的基线余量。[HBL Selberg 命题 2](https://arxiv.org/pdf/1504.00533#page=9) · [原窗加权式](Chen39CaiPhysicalPointwise.lean#L132) · [既有原窗主尺度和误差预算](Chen39P11QuotientOmega.md)

普通组现有 `reverse_sieve_remainder_log_saving` 已给实际有符号逆向三素积余项，使用本身的固定五余因子窗口、低一高二库存、\(Y-1\ge X^{1/4}\)、给定的行支持以及两个模块指数 \(0.001,0.498\)。最新 `actual_reverse_stock_upper` 允许在这个固定库存内加入任意保留谓词，仍沿用两个积端点、原库存与支持级别。其统一 PNT、对角线处理、一般有界双曲卷积高导子界和素数窗 Siegel–Walfisz 可以复用。该库存和 \(0.499\) 支撑无法直接覆盖任意蔡标签三素积、四标余积和 \(12\) 到 \(199\) 的尾项。官仓薄箱接口还要求指定坐标 \(\ge X^{1/8}/2\)，而 \(k\ge12\) 的原尾域允许所有坐标的对数指数接近 \(1/k\)，低于 \(1/8\)。当前 Lean 已核精确前缀、原窗一致 PNT、有限库存夹逼及 CRT 重数归并。HBL 任意固定长度加权 BV、对数箱薄边的渐近归并、任意维尾积分和混合 Selberg 的实际渐近主项仍走本文的纸面证明。[普通组最新实际上筛](../normal-sol/Chen39TripleBVReverseSieve.lean#L73) · [统一 PNT 与对角线](../normal-sol/Chen39TripleBVStockAudit.lean#L11) · [素数窗 Siegel–Walfisz](../normal-sol/Chen39PrimeProductBVLibrary.lean#L142) · [官仓薄箱接口](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/PandingEndpointBound.lean#L762)
