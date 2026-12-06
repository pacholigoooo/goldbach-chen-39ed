# 39ed B 支的增长余因子

固定 \(W=30\) 或 \(210\) 的原物理余类 \(u\equiv a\pmod W\)，写 \(v=5u-2\)。保留原整数窗 \(I\subset[cX,CX]\)，令 \(V\) 为其右端对应的最大 \(v\)，\(D=\lfloor\sqrt X/\log^5 X\rfloor\)。下文的项一直使用 \(v=md\) 的同一个 \(u=(md+2)/5\)。Lean 已将任意 \(m,d\) 集合上的带权和精确换序，并验证切 \(m\) 的严格端点。[有限反转与窗口](Chen39CenterGrowthBands.lean)

## 不带额外真端点的有号块

已经核对一个真正超过平方根的无条件真权块。取 \(d=e r_1r_2\)，\(r_1,r_2\) 为真素，三个指数窗分别为 \((.02990,.02995]\)、\((.07790,.07795]\)、\((.39225,.39235]\)。令 \(e\) 与 \(W\) 互素，并排除两条标签带的素因子。每个这样的 \(d\) 只计一次。块内 \(X^{.50005}<d\le X^{.50025}\)，对应原窗的实际余因子 \(m\) 在两条比例常数乘 \(X^{.49975},X^{.49995}\) 之间。该块的有号贡献为任意固定 \(A>0\) 的 \(O_A(X/\log^A X)\)，还可以对真实 \(m\) 再取任意区间。Maynard III 定理 1.2 的绝对 AP 误差负责真素数边际。其参考项保留 \(\mu(e)\)，由带同点上下端的 Mertens 消去。固定比例窗且不另截 \(m\) 时，这段逐项绝对和仍是 \(\asymp_W X\log^2X\)。[逐项应用与参考项证明](Chen39LongDivisorMaynardAudit.md) · [指数和 CRT 证书](Chen39LongDivisorMaynardBox.lean) · [Maynard III 定理 1.2](https://arxiv.org/pdf/2006.08250#page=3)

此前逐模素数误差还可支付另一块，且这块的 \(d\) 形状任意。令
\[
D'=\left\lfloor\frac{\sqrt X}{\log^3X\log\log X}\right\rfloor.
\]
原长项中的 \(V/(D'+1)<m\le V/(D+1)\) 自动有 \(D<d\le D'\)，因为 \(md=v\le V\)。在任何子区间 \(M_0<m\le M_1\) 上，由已编的真素进程误差及分部求和，真值与进程主量之差是 \(O(D'\sqrt X\log^3 X)=o(X)\)。主量是 \(\mu(d)/\varphi(Wd)\) 乘
\[
\frac15\int_{v_0<v\le V}\mathbf1_{dM_0<v\le dM_1}\log(v/d)\,dv,\qquad v_0=5u_0-2 .
\]
对固定 \(v\)，指示函数在 \(d\) 上是一个区间，乘的对数在此区间单调且为 \(O(\log X)\)，总变差也是 \(O(\log X)\)。积分后的总变差至多 \(O(X\log X)\)。在 \(D<d\le D'\) 上分部求和，固定 \(W\) 的 \(\mu/\varphi\) 前缀界给 \(o(X)\)。因此整个顶部带可付，余因子端点之比约为 \(\log^2X/\log\log X\)。这里使用前一轮所用的官仓逐模入口。按通常 Bombieri–Vinogradov 的固定对数指数取两道更低的短除数截断，也得到对应的无条件版本。[顶部截断的严格算术](Chen39CenterGrowthBands.lean) · [官仓级数误差](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/GrhProgressionError.lean) · [Mertens 余量](https://arxiv.org/abs/2208.06141)

## 保留真左陈和额外右端

Maynard 的有号块证明使用普通真素数 AP。它能乘每个 \(d\) 的系数及其区间权。对 \(u\) 逐点追加陈指示函数需要另一个加权 AP 定理。下面是一条可保留全部额外真端点的绝对收费，在真正增长的余因子区间上小于 \(X/\log^4X\)。

取 \(n\equiv16\pmod{30}\) 在原目标窗内，取原右窗内 \(v\asymp X\)、\(n-v\gg X\) 的同点区间，例如 \(5X/6<v\le7X/8\)。令 \(u\equiv5\pmod6\) 真素，逐点保留 \(v+6\) 真素、\(\Omega(v+8)\le2\) 和真左陈 \(p=n-v\)。由 \(p\equiv23\pmod{30}\)，\(p+2=5w\) 且 \(w\) 真素，这一步独立于 \(v\) 的素性。真 \(v\) 的权留在被反转的 Mangoldt 因子中，分解后用同一个 \(v=md\) 检查所有上述伴随。[真见证的精确因子化](Chen39CenterGrowthBands.lean)

先把两条素标签变窄为单个二倍窗 \(r_1\asymp X^{.02990}\)、\(r_2\asymp X^{.07790}\)，取 \(d=e r_1r_2\)。任取一个二倍余因子窗 \(M<m\le2M\)，\(X^{.4997}\le M\le X^{.501}\)，并允许保留 Maynard 块的 \(e\) 截断及所有原窗裁剪。这个块即使逐项取绝对值，也有一致于这些 \(n\) 和窗端点的上界
\[
 \ll X\frac{(1+\log\log X)^6}{\log^5 X}.
\]
因此可以同时扣除 \(O(\sqrt{\log X})\) 个相邻二倍窗，允许余因子端点之比增长为 \(\exp(c\sqrt{\log X})\)。总费用仍是 \(o(X/\log^4 X)\)。固定两条二倍标签只用于这条带真左陈的绝对界。

证明如下。令 \(z=\lfloor X^{1/10000}\rfloor\)。固定 \(m,r_1,r_2\)，设 \(b=m r_1r_2\)，则 \(v=be\)。选 \(r_0=1\) 表示 \(v+8\) 无不超过 \(z\) 的素因子，否则取其最小素因子 \(r_0\le z\)。后一情况下 \(v+8>r_0^2\)，而 \(P_2\) 迫使 \((v+8)/r_0\) 真素。此切分保留大素数平方。实际轮上 \((r_0,5Wb)=1\)。确实 \(v+8\equiv1\pmod{30}\)，若 \(W=210\) 则所选 \(a=131,191\) 的 \(v+8\bmod7\) 分别为 3、2，而 \(r_0\mid b,v+8\) 会给 \(r_0\mid8\)。因此 \(v\equiv5a-2\pmod{5W}\) 和 \(r_0\mid v+8\) 把 \(e\) 放到模 \(5Wr_0\) 的一行，变量窗长度至多 \(O(X/(br_0)+1)\)。[真伴随与小因子排除](Chen39CenterGrowthBands.lean)

在该行，对 \(\ell>11\) 且 \(\ell\nmid 5Wbr_0\) 的筛素数，避开 \(v\) 的五个剩余类
\[
 -2,\quad-6,\quad-8,\quad n,\quad n+2\pmod\ell .
\]
前四枚真素数 \(u,v+6,p,w\) 与第五个已检查的伴随在同一点上。用 \(v\) 的仿射系数可逆把根送入行变量，对 \(\ell\nmid(n+2)(n+4)(n+6)(n+8)(n+10)\) 五根互异。舍去这些例外筛素数，至多损失 \(O((1+\log\log X)^5)\)。

为核对均匀性，可用以下初等 Selberg 计算。写 \(\rho(\ell)=5\)、\(g(\ell)=\rho(\ell)/\ell\)、\(h(\ell)=g(\ell)/(1-g(\ell))\)，在允许的平方自由积上乘法延拓。取 \(R=z^{32}\)，\(G=\sum_{d\le R}h(d)\)。CRT 的主二次型经 \(y_r=\sum_{r\mid d}\lambda_d g(d)\) 对角化为 \(\sum_r y_r^2/h(r)\)，约束为 \(\sum_r\mu(r)y_r=1\)。取 \(y_r=\mu(r)h(r)/G\) 给值 \(1/G\)，回代得 \(|\lambda_d|\le\prod_{\ell\mid d}(1-g(\ell))^{-1}\le d\)。取模的 CRT 误差至多 \(\rho([d,e])\le de\)，总余项 \(O(R^6)\)。全部 \(h\) 质量下的期望 \(\log d\) 至多 \(10\log z\)，由 \(\sum_{\ell\le z}\log\ell/\ell\le2\log z\) 得到，后式可直接从 \(\lfloor z\rfloor!\) 证明。Markov 给 \(G\) 至少是总质量的一半。主密度因此至多 \(O((1+\log\log X)^5/\log^5X)\)。这里对碰撞和坡度质因子的损失可把不超过 \(\log X\) 的素数计入 Euler 乘积，较大素因子的倒数和为 \(O(1)\)。

最后乘真正的 \(|\mu(d)|\log m\log u\le O(\log^2 X)\)。对 \(m\) 的二倍窗取 \(\sum1/m=O(1)\)，两个素标签分别给 \(O(1/\log X)\)，\(r_0\) 给 \(O(1+\log\log X)\)，得到所声称的上界。所有 CRT 余项合计至多 \(X^{.609+o(1)}z^{193}\log^2X=O(X^{.7})\)，对 \(n\) 一致。这个上筛步骤是纸面证明，有限权重转接、左陈因子和真实局部排除均已编译。[同点权的有限绝对预算](Chen39CenterGrowthBands.lean)

同一个计算还支付不要求素标签的粗糙块。只在该子块要求 \(v\) 无 \(\le z\) 素因子，则 \(m,d\) 都粗糙。对 \(d\) 加根 \(v=0\)，得到六根，碰撞积再乘 \(n\)。对二倍 \(m\) 窗的一维上筛给 \(\sum_{m\ {\rm rough}}1/m\ll1/\log X\)。同样得到 \(O(X(1+\log\log X)^7/\log^5 X)\)，允许相同数量级的二倍窗。若把粗糙性加到整个反转公式的测试上，真素对的目标权会保留，短主项则需要按新测试重新计算。

## 留下的有号输入

同一超平方根带中 \(d\) 为素数的部分仍在补集。完整真权尾项若有 \(L_{D,B}\ge-(1-\eta)H\)，就会直接给固定 \(W,a\) 行内 \(\gg H/\log^2X\) 个 \(u,5u-2\) 同为素的点。用一个已含这一级正余量的全尾项定理会先给出所求固定素数对。现有单臂素数 AP、卷积 AP 和乘 \(\mu(p+2)\) 的结果各有上述明确适用边界。[完整尾项的强度](Chen39LongDivisorMaynardAudit.md) · [Lichtman 预印本的固定移位结果](https://arxiv.org/abs/2611.28392)
