# 短进程中按导子和零点密度分开计费

令 \(L=\log X,\ h\asymp X^\theta\)，其中 \(3/5<\theta<1\)。若 \(D<(3\theta-1)/4\)，则存在 \(\eta>0\)，对 \(y\asymp X\) 中除 \(O(X^{1-\eta})\) 个整数窗位以外，有
\[
 \sum_{q\le X^D}\tau(q)^B
 \max_{(a,q)=1}\left|\sum_{p\equiv a(q)}\log p\,w((p-y)/h)
       -\frac{h\int w}{\varphi(q)}\right|\ll_{A,B,w} h/L^A .
\]
其中 \(A,B\) 固定，\(w\) 是支撑于 \((0,1)\) 的固定光滑函数。可取 \(0\le w\le1,\ \int w>1/2\)。这是对起点的幂次例外，模数的低导子部分在每个起点只需要对数节省。

**低导子。** 取 \(0<\kappa<\theta-1/2\)。所有被计的素数都大于进程模数。把已扣主项的字符和按本原导子 \(d\) 分组，Möbius 反演给固定 \(d\) 的低部上界 \(\sum_{c\mid d}\varphi(c)E_c(y)\)，其中 \(E_c\) 是同一光滑素数窗的最大进程误差。用
\(\sum_{q\le X^D,\ d\mid q}\tau(q)^B/\varphi(q)\ll L^{O_B(1)}\tau(d)^B/\varphi(d)\)
并再次交换 \(d,c\)。小于 \(X^\kappa\) 的全部导子只费 \(L^{O_B(1)}\sum_{c\le X^\kappa}\tau(c)^BE_c\)。Matomäki 引理 3、部分求和及 Cauchy 给每个 \(y\) 的任意对数省；权 \(\log p\) 也由分部求和加入。[原短窗全模定理](https://www.impan.pl/shop/en/publication/transaction/download/product/82095#page=3)

**其余导子。** 取小的固定 \(\epsilon>0\)，令 \(d\asymp R=X^r,\ r\ge\kappa-o(1),\ T=X^{1-\theta+\epsilon},\ s=2r+1-\theta+\epsilon\)。倍数费用为 \(R^{-1}X^{o(1)}\)。对本原非主字符用光滑显式公式。每个零点 \(\rho=\beta+i\gamma\) 的项为 \(h\int w(v)(y+hv)^{\rho-1}dv\)，符号不影响上界。反复分部积分可把 \(|\gamma|>T\) 的总费用降到 \(hX^{-2}\)。平凡零点等解析端项按 \(O(hX^{-1}L^{O(1)})\) 逐字符付费。从 \(\Lambda\) 换至素数的高导子误差，按字符数及全段的 \(X^{1/2+o(1)}\) 个素幂，起点平均只费 \(h X^{D-1/2+o(1)}\)。

把 \(\beta\ge1/2\) 按 \(1/L\) 分层，设 \(1-\beta=u+O(1/L)\)。层中所有这些字符的零点数 \(N\ll X^{m+o(1)}\)，其中 \(m=3su/(1+u)\)，也可允许任意小的固定指数误差。\(u\ge1/4\) 用 Montgomery 的 \(3(1-\sigma)/(2-\sigma)\) 密度界，\(u\le1/4\) 用 \(12/5+\epsilon'\) 的通用密度界并将 \(\epsilon'\) 取小。实零也在这个计数中。[Montgomery 第 12 章](https://link.springer.com/book/10.1007/BFb0060851) · [混合密度的范围及出处](https://arxiv.org/pdf/1405.6592#page=2)

每个零点逐项取绝对值给 \(hX^{-u+o(1)}N/R\)。另对每个字符先取起点均方，同一 \(v\) 下两项在 \(y\asymp X\) 的归一内积至多 \(O(X^{-2u}/(1+|\gamma-\gamma'|))\)。单位高度零点数 \(O(L)\)，行和只耗对数，再按字符 Cauchy 得 \(hX^{-u+o(1)}\sqrt N\)。两界取小后的指数为
\[
 -u+\min\{m-r,m/2\}.
\]
因 \(3s<2(1+r)\) 有固定余量，若 \(u\ge r\) 则 \(m/2<u\)；若 \(u\le r\)，代入 \(3s=2(1+r)\) 后 \(m-r-u=(u-r)(1-u)/(1+u)\)，实际取值严格更小，\(u=0\) 也有 \(-r<0\)。在 \(r\ge\kappa/2\) 的紧区间上统一省一固定幂。对 \(\beta<1/2\) 直接用 \(\sqrt N\ll X^{s/2+o(1)}\) 与 \(s<1\)。合计后 Markov 即得所述例外。对于完整的光滑进程误差，起点移动一个单位至多改变 \(O(L(1/q+1/h))\)，故积分估计同样适用于整数窗位。

对固定真右端的单母列 Greaves 筛，这给了无条件幂次例外版本。\(H\ge X^{.790},X^{.676},X^{.607}\) 分别使商为 \(P_3,P_4,P_5\)。取 \(D>1/(j-\delta_j)\) 后仍留严格余量，可保留任何预定个数的小素标签。例外数均计窗位。[固定真右端及标签](Chen39FixedRightTaggedCofactor.md)

上式取两种计费的较小者后严格为负，以及公共窗的两个平移引理，已在 Lean 4.36.0 严格模式下验证，三个声明只用标准公理。零点密度、显式公式和筛法计数为上文的纸面证明。[Lean 源码](Chen39ShortConductor.lean)
