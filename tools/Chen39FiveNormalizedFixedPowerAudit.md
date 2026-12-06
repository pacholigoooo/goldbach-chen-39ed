# 39ed 第二支的归一双真陈与八式固定幂粗糙

对 \(T\equiv16\bmod30\) 的原目标窗，取 \(N_0=\lfloor3X/5\rfloor\)、\(N=\lfloor N_0/5\rfloor\)、\(s=(T+4)/5\)。取固定 \(c,\gamma,\delta>0\)。每个充分大尺度，除 \(O(X^{1-\delta})\) 个原目标外，至少
\[
cX/(1+\log X)^8
\]
个不同 \(v\) 同时满足以下条件。

- \(u=s-v\)，\(u,v\) 都是真陈素数，并且 \(p=5v-2,\ q=5u-2\) 在原物理窗 \((N_0,2N_0]\)，\(p+q=T\)。
- \(v,v+2,p,u,u+2,q,q+6,q+8\) 全无不超过 \(X^\gamma\) 的素因子，归一八式乘积平方自由。\(p+2=5v\)、\(q+2=5u\) 是真正半素数。

这将官仓已验的归一陈权用于双边掩码。它保留的是归一变量 \(u,v\) 的真陈条件，原冻结式另外要求 \(p,q,q+6\) 真素和 \(q+8=P_2\)。

原六式乘积恒等于 \(25[p v q u(q+6)(q+8)]\)，因为 \((p+2)(q+2)=25vu\)。因此这条模 \(30\) 行的候选与旧的原六式全积平方自由集合不交。剥掉两个相邻移位各自的因子 \(5\) 后，可以要求余下全积平方自由。由于 \(u,v\) 都是真素且固定幂粗糙，大尺度 \(u,v\ne5\)，这也使原六式各自平方自由。若 \(u=v\)，两个位置出现同一个素因子，所以全积平方自由会删去该点，每个目标上至多一处。 [原窗 Lean 下界](Chen39FiveNormalizedOriginal.lean#L127) · [固定因子五及不交](Chen39FiveNormalizedStripFive.lean)

## 原物理窗的八根

归一 \(s\equiv4\bmod6\)，并有 \(5(2N)\le4s\le7(2N)\)（充分大 \(X\)）。区间
\[
 I(s)=\{v:N<v\le2N,\ N<s-v\le2N\}
\]
长度至少 \(N/2-O(1)\)。取上述归一轮模在 \(v\equiv a,\ u\equiv b\bmod210\) 上同时满足八式通过 \(2,3,5,7\)。每个目标有一条相容行。对 \(\ell>7\) 的联合根数为 \(\rho_\ell(s)\le8\)，定义
\[
 V_s(t)=\prod_{7<\ell\le t}(1-\rho_\ell(s)/\ell).
\]
均匀地 \(V_s(t)\gg(1+\log t)^{-8}\)，因为 \((1-8/\ell)/(1-1/\ell)^8=1+O(\ell^{-2})\) 且各因子正。反射 \(v\leftrightarrow u=s-v\) 是每个 \(\ell\) 的双射，故同一个 \(V_s\) 归一两边。 [八式轮与物理关系](Chen39FiveNormalized.lean) · [局部根表](Chen39FiveNormalizedAudit.md)

## 八根相对除数矩

Lean 已核验八根有限上下筛、同密度仿射行、统一的八次对数密度比较、原物理窗的相对除数矩、\(NV_s(w)/3360\) 的真实粗数行主项和双边卷积总装。 [八根筛](ChenEightSieve39.lean) · [欧拉乘积](ChenEightDensity39.lean) · [原物理窗八式相对矩](Chen39FiveNormalizedMoment.lean#L94) · [归一 Lean 下界](Chen39FiveNormalizedFinal.lean#L45)

记 \(B=3N\)。对固定 \(m\)，任取上述一行、八式中的任一个 \(F(v)\)，以及其中八式都通过 \(t\) 的任意子集 \(A_t\subseteq I(s)\)。取 \(t\le w\le B^{\varepsilon_0}\)。存在固定 \(C,D,\varepsilon_0>0\)，使
\[
 \sum_{v\in A_t}\tau(F(v))^m
 \le C B V_s(w)
 \left(\frac{1+\log(B+3)}{1+\log(t+1)}\right)^D. \tag{1}
\]
参数独立于 \(s,t,w\) 与所选轮模行。任意固定阶的八式中若干除数函数的乘积也有同类结论，对最多八个因子用 Hölder 即可。

各 \(F\) 的斜率绝对值为 \(1\) 或 \(5\)，在本行上恒 \(0<F(v)\le4B\)。取 \(Y_0=\lceil B^{1/64}\rceil\)。官仓的短除数和以 \(k=128\) 给
\[
 \tau(F(v))^m\le 2^{128m}
 \sum_{\substack{d\mid F(v)\\d\le Y_0^2}}\tau(d)^{128m}.
\]
充分大时 \(Y_0^2\le B^{1/16}\)，并且真 \(d\) 的每个素因子都 \(>t\) 且与 210 互素。因此 \(F(v)\equiv0\bmod d\) 是一个剩余类，与轮模合为一个模 \(210d\) 的行，不删任何 \(V_s(t)\) 因子。对它在这条行内用固定维基本引理的上筛。给出
\[
 \#\{v\in A_t:d\mid F(v)\}\ll (B/d+1)V_s(t)+t^{4J}
\]
，其中 \(J\) 是一个固定足够大的筛级比。确切地，级取 \(t^J\)，每个平方自由筛指数 \(e\) 的余类数 \(\le8^{\omega(e)}\le e^3\)，故总余项 \(\ll t^{4J}\)。\(t\le7\) 时可直接数这条行。这个基本引理只要求 \(g(\ell)=\rho_\ell(s)/\ell\le8/\ell\) 且 \(g\le8/11<1\)。 [官仓短除数和](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L32386) · [一般维基本引理的用法，Heath-Brown–Li §3.2](https://arxiv.org/pdf/1504.00533)

主项的标记和 \(\sum_d\tau(d)^{128m}/d\) 只含素因子 \(>t\)，由欧拉积与 Mertens 控制为 \(O_m((1+\log B)/(1+\log(t+1)))^{D_m}\)。例如各素数因子为 \(1+O_m(1/\ell)\)，素数幂高阶项绝对和 \(O_m(\ell^{-2})\)。又 \(V_s(t)/V_s(w)\ll((1+\log B)/(1+\log(t+1)))^{D_0}\)，因为 \(-\log(1-\rho_\ell/\ell)\ll1/\ell\) 对 \(\ell\ge11\) 一致。舍入费总计 \(\ll_m B^{1/10}w^{4J}\)，这里短除数权 \(\tau(d)^{128m}\ll_{m,\epsilon}d^\epsilon\) 取固定小 \(\epsilon\)。选固定小 \(\varepsilon_0\) 便可令它 \(\ll B^{1/2}\)，由 \(BV_s(w)\gg B/(1+\log B)^8\) 吸收。这证明 (1)。

## 双边掩码与两类费用

在归一块取已验的 genuine、model、canonicalU 与 canonicalDebit，分别记为 \(\nu,m,e,d\)。点态公式给 \(\nu\ge m+e-d\) 且 \(\nu,m,d\ge0\)。\(\nu,m\) 支撑物理块及其原相邻两式 \(w\)-粗糙处，\(\nu\ne0\) 给真正陈素数。固定秩 \(Q\) 后，\(\nu,m\ll_Q L=\log B\)、\(m=m_0\) 在其干净物理支持上且 \(m_0\ge c_0\alpha^2 L\)，\(\alpha=\operatorname{rankAlpha}Q\)。\(e\) 满足 \(\|\widehat e\|_\infty\le N^{1-\kappa}\)、\(|e(n)|\ll_Q L\tau(n)^4\tau(n+2)^4\)，\(\kappa=\operatorname{savingExponent}\alpha\)。 [已验同一块与傅里叶界](QuantRowsToJoint39ExplicitFourier.lean#L99) · [实际余项的点态除数界](QuantRowsToJoint39RawBound.lean#L136)

在左变量上令 \(F_L=1\) 当且仅当 \(v,v+2,5v-2\) 同过阈值 \(Y\)。右变量的 \(F_R\) 要求 \(u,u+2,5u-2,5u+4,5u+6\) 同过 \(Y\)。两边都把原两式包含在内，这为底块费用提供所需支撑。行遮罩分别乘入两边。对每个原目标的相容行，点态两次使用 \(\nu\ge m+e-d\) 给
\[
(\nu F_L)*(\nu F_R)\ge
(mF_L)*(mF_R)
+(eF_L)*(\nu F_R)+(mF_L)*(eF_R)
-(dF_L)*(\nu F_R)-(mF_L)*(dF_R).
\]
这里横坐标始终真 \(v,u=s-v\)，每个卷积中两边都截在同一物理块。\(m_0^2\) 乘上全八式 \(w\)-粗糙的计数给主项 \(\gg \alpha^4 NL^2 V_s(w)\)。这项计数直接用该行的下位基本引理，密度 \(V_s(w)\) 和 \(O(w^{4J})\) 余项同 (1)；物理行长度 \(\gg N\)。

原两项 \(d\) 费用沿用官方 last-occupied 逐点分解，两个方向相同。把支撑切在本方向的原两式过 \(\min(Y,\mathrm{bottom}(w,j))\)，对手的原两式因 \(\nu\) 或 \(m\) 均过 \(w\)，两端额外式有 \(F_L,F_R\) 因子过 \(Y\)，所以每片确实有全八式在该小截断处干净。用 (1) 取代六根矩，几何秩项产生
\[
 O\big(\operatorname{poly}(Q) B L^2 V_s(w)(\delta_Q+2^{-Q})\gamma^{-D}\big)
 +O_Q(L^2 B/z_{\rm old}),
\]
其中 \(Y=\lfloor B^\gamma\rfloor\)，\(z_{\rm old}\ge B^{1/16}\) 是原平方尾阈值。干净原两式的首项在 \(t=Y\) 支付，非干净项在底块 \(t=\min(Y,\mathrm{bottom})\) 支付。原证明的点态系数、几何和与平方尾没有使用额外线式的具体取值。 [旧点态费用和分片](QuantRowsToJoint39Debit.lean#L20)

把 \(eF_i\) 写成 \(eU_i-e(U_i-F_i)\)。\(U_i\) 是对同侧三式或五式乘积作同一均匀偶阶分箱上权，横秩 \(H=Q\)，斜率 \(b'\) 固定。若 \(U_i-F_i>0\)，最低占用块上命中素因子的数目超过 \(2(H+b'j)\)。最低块以下，同侧全三式或五式干净，另一侧 \(F\) 保证全部对手式过 \(Y\)。故在 \(t=\mathrm{bottom}(Y,j)\) 真有八根。基于 \(\tau(F_1\cdots F_k)\le\prod_i\tau(F_i)\)，原底块偿付证明把 \(U_i-F_i\) 按 \(2^{-2(H+b'j)}\) 乘上同侧除数函数积的平方来上控。与 \(|e|\) 的两式四阶矩相乘，再用 (1) 支付。本片的相对倍率至多 \(O((2^{j+1}/\gamma)^D)\)。取 \(2b'\ge D+1\)，两项辅助费用合为
\[
 O\big(\operatorname{poly}(Q)BL^2V_s(w)(2/\gamma)^D2^{-2Q}\big).
\]
两侧被乘的对手分别是 \(\nu F_R\) 和 \(mF_L\)，因此都支撑实际相邻两式过 \(w\)，且 \(\ll_Q L\)。 [原点态底块偿付与几何和](QuantRowsToJoint39Auxiliary.lean#L519)

## 傅里叶门槛与选参

每个 \(U_i\) 的方自由模数支持 \(d\le Y^{8(H+b')}\)，只用分箱几何。对每个模数按全部 \(d\) 个剩余类上估，每个遮罩的傅里叶系数 \(\ell^1=1\)，每个支持系数绝对值至多一。总频移代价至多 \(Y^{16(H+b')}\)。保守地取
\[
 H=Q,\qquad \gamma=\frac{\kappa}{128(Q+b')}.
\]
则两边各有 \(\|\widehat{eU_i}\|_\infty\ll_Q N^{1-3\kappa/4}\)，再乘固定轮模行遮罩仍无损。混合两卷积各由 Parseval 得总平方能量 \(O_Q(N^{3-3\kappa/2}L^2)\)。主项统一 \(\gg_Q N/(1+\log N)^6\)，故除 \(O_Q(N^{1-\kappa})\) 个归一目标外，两个误差可留任意指定小倍数的主项。只需在至多 \(210^2\) 条轮模行上取并，再按原 \(T\) 单射拉回。 [原辅助傅里叶的频移来由](QuantRowsToJoint39Auxiliary.lean#L270)

参数顺序是先固定八根基本引理和有限阶矩所需的 \(D,J\)，再取旧块底秩斜率 \(b\) 与附加斜率 \(b'\)。随后令 \(Q\) 足够大，先保证 \(w\le B^{\varepsilon_0}\)，再使两种相对费用低于 \(c\alpha^4\)。因 \(\kappa\asymp\alpha\asymp Q^{-3}\)，所取 \(\gamma^{-1}=O(Q^4)\)，而 \(\delta_Q\) 与 \(2^{-Q}\) 指数衰减。最后令 \(N\) 趋无穷，此时平方尾与 Brun 舍入均由 \(V_s(w)\gg(1+\log B)^{-8}\) 吸收。此顺序无需让 \(Q\) 随目标或尺度增长。

于是实际 \(\nu F_L*\nu F_R\gg_Q N L^2 V_s(w)\)。每个见证权 \(\ll_Q L^2\)，得 \(NV_s(w)\) 个不同见证的对应下界。删去 \(u=N+1\) 或 \(v=N+1\) 的至多两个点，使 \(p,q\) 严格在 \((N_0,2N_0]\)。将 \(\gamma\) 缩小固定一半，保证原 \(X^\gamma\) 落在归一 \(Y\) 以下。 [原窗口和例外集的 Lean 还原](Chen39FiveNormalizedOriginal.lean#L127)

## 同一原窗口的平方自由扣减

设 \(\eta=\min(\gamma,1)/2>0\)，\(R=\lfloor X^\eta\rfloor\)。固定 \(s\)，八式的每个实际取值 \(F_i(v)\) 都在 \([1,4X]\)，且在候选上对 \(v\) 单射。因此第 \(i\) 式存在 \(r^2\mid F_i(v)\)、\(r>R\) 的点数至多 \((4X+1)/R\le 10X^{1-\eta}\)。对反射方向相反的两式 \(F_i=a_i v+b_i\)、\(F_j=a_j(s-v)+b_j\)，公共素因子 \(r\) 必整除固定目标整数
\[
 D_{ij}(s)=a_i a_j s+a_j b_i+a_i b_j.
\]
原窗保证 \(D_{ij}(s)>0\) 且 \(D_{ij}(s)\le X^2\)。因而至多 \(2/\eta\) 个大于 \(X^\eta\) 的素因子可收费，每个至多对应 \(4X/r\le 4X^{1-\eta}\) 个候选。方向相同的两个不同式的相应行列式是非零常数，其绝对值至多 \(50\)。这部分在 \(R\ge50\) 后消失。在 \(u=v\) 点，两个不同位置上的同一个真素数本身就在异向公共因子尾中。

八个单式尾和至多 \(64\) 个有序配对尾总计至多 \((80+512/\eta)X^{1-\eta}\)，对每个原窗目标一致。它最终小于真计数下界的一半。八式全积平方自由的原窗子族仍有 \(\gg X/(1+\log X)^8\) 个不同 \(q\)，保留同一幂次例外集。剥两个 \(5\) 后的六式乘积是八式乘积的因子，每个原式也分别平方自由。 [有限平方与公共素因子尾](Chen39FiveNormalizedSquareTails.lean) · [原窗平方自由下界](Chen39FiveNormalizedSquarefree.lean)
