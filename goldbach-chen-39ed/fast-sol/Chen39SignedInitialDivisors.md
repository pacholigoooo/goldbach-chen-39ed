# 真陈库存上的有号首段与多标截段

取原目标 \(X+\lfloor X/2\rfloor<n\le2X,\ n\equiv4\pmod6\)，原物理右窗 \(I\)，\(p=n-q,\ t=q+6,\ m=qt,\ L=\log X\)。按各个原轮预先固定真右库 \(F_\alpha\)。它满足 \(u\) 真素、\(v\) 在旧 \(B(v)\) 的真实 \(P_2\) 支撑，\(5uvqt\) 平方自由且 \(P^-(m)>y=X^\alpha\)。因此 \(q+2,q+8\) 都是实际 \(P_2\)。令 \(\mathcal B_n\) 为其中左端是真陈素数且 \(p,p+2\) 保留原转移固定幂粗度 \(X^\gamma\) 的点。式 (23) 使用同一批点，给
\[
 M_n=|\mathcal B_n|\gg {\cal Z}_n,\qquad
 {\cal Z}_n=\alpha^{-2}{\cal Y}_n,\qquad {\cal Y}_n={\cal S}_T(n)X/L^6,\qquad
 {\cal S}_T(n)=\prod_{7<\ell\le T}\frac{\ell-\nu_\ell(n)}{\ell-6},\quad
 \nu_\ell(n)=|\{0,-2,-6,-8,n,n+2\}\bmod\ell| .
\]
这里 \(T=L^{B_0},\,B_0>1\)，\(\gamma\) 为 \(A=5\) 的真左转移选定的固定指数。写出 \(\alpha^{-2}\) 是因为旧式 (1) 的第一乘积 \(\prod_{7<\ell\le y}(\ell-4)/(\ell-2)\asymp(\alpha L)^{-2}\)，真伴随下权的固定余量和左转移常数都可在缩小固定 \(\alpha\) 时沿用。主项下界常数可与充分小的固定 \(\alpha\) 无关，尺度起点依赖它。先固定所需最高标数 \(J\ge3\)，再选充分小的固定 \(\alpha>0\)。下文的 \(\lambda>0\) 也固定，令 \(\beta=(1+\lambda)\alpha,\ z=X^\beta\)。标是 \((y,z]\) 内整除同一 \(m\) 的真素数，记标数 \(h=h(q)\)。[物理轮、原点权及式 (23)](../astra-central/marked-loss-1203/PhysicalJointLambda2.md#去掉联合莫比乌斯只保留两枚真实短因子) · [真陈左端的固定右库转移](../Chen39LogSparseTrueLeft.md)

## 六形上筛与同一主量

固定 \(j\le J+1\) 枚不同的标 \(r_i\) 及各自整除 \(q\) 或 \(t\) 的方向。因 \((q,t)=1\)，同枚素数只有一个方向。所选点在模 \(1050\prod_i r_i\) 的一个 CRT 类。选 \(\lambda_0<1/J\)。取独立于 \(\alpha\) 的固定 \(\zeta<\min(\gamma,.15)\)，置 \(Z=X^\zeta\)，再预取 \((1+\lambda_0)\alpha<\zeta\)。在 \(7<\ell\le y\) 筛同点六形，恰有 \(\nu_\ell(n)\) 个禁止类。在 \(y<\ell\le Z\) 继续筛 \(u,v,p,p+2\)，禁根集合缩为 \(\{-2,-8,n,n+2\}\bmod\ell\)，根数记作 \(\nu'_\ell(n)\)。去掉强制 5 的两支在此给同一根集合。略去 \(\ell=r_i\) 以保证轮外步长可逆，只多固定倍数，因为这些素数全大于 \(y\)，且个数至多 \(J+1\)。

若 \(\ell>7\) 有碰根，必有 \(\ell\mid\Delta_n=\prod_{i\in\{0,2\},\,a\in\{0,2,6,8\}}(n+i+a)\)。这些因子均为正且为 \(O(X)\)，故 \(\sum_{\ell>T,\ \ell\mid\Delta_n}1/\ell\ll L/(T\log T)=o(1)\) 一致于 \(n\)。于是
\[
 \begin{aligned}
 V_{6,4}(y,Z)
 &= {\cal S}_T(n)\prod_{7<\ell\le y}(1-6/\ell)
                         \prod_{y<\ell\le Z}(1-4/\ell)(1+o(1))\\
 &\asymp_\zeta {\cal S}_T(n)(\log y)^{-6}
                                      (\log y/\log Z)^4
 \asymp_\zeta \alpha^{-2}{\cal S}_T(n)L^{-6}.
 \end{aligned}                                                               \tag{1}
\]
这里 \(V_{6,4}\) 表示略去标签前的六根及四根生存积。上式中的 \(1+o(1)\) 来自 \(T<\ell\le y\) 的 \((\ell-\nu_\ell)/(\ell-6)\) 与 \(y<\ell\le Z\) 的 \((\ell-\nu'_\ell)/(\ell-4)\)。固定轮已在进程步长内。上筛和供给使用同一个 \({\cal S}_T\) 以及同一个 \(\alpha^{-2}\)，没有额外的 \(\log\log X\) 因子。[Mertens 乘积](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

可直接对整数进程用分块偶阶 Bonferroni 上权。素数块 \((Z^{2^{-i-1}},Z^{2^{-i}}]\) 用偶阶 \(2(b+i)\)，一直到底端 7。每块的禁止概率总和有上界，存活积有统一正下界。块模型的相对超额至多为 \(C^{2(b+i)+1}/(2(b+i)+1)!\) 的绝对常数倍，故全积模型至多为 \(O(V_6(Z))\)。展开系数绝对值至多 1，支撑在 \(e\le Z^{4b+4}\)。每个 \(e\) 上的整数端点误差至多 \(6^{\omega(e)}\)。令 \((4b+4)\zeta\le1/5\)，单个标签类的误差为 \(O(X^{1/5}L^5)\)。主项用同一实际区间长度算完后，以 \(X/(1050\prod_i r_i)\) 上界进程长度。取 \(\lambda\le\lambda_0\) 且 \((J+1)(1+\lambda_0)\alpha\le1/5\)，则全部标签的误差和为 \(O(X^{1/2})\)。

记 \(E_j(n)=\sum_{\mathcal B_n}\binom{h(q)}j\)，每枚标签至多两种方向。由 (1) 及素数倒数和，
\[
 E_j(n)\le C{\cal Z}_n\frac{(2\log(1+\lambda))^j}{j!}
                         +O({\cal Z}_n/(\alpha L)+X^{1/2}),\quad 0\le j\le J+1 . \tag{2}
\]
常数可依赖固定 \(\gamma,J,\lambda_0\)，对充分小的固定 \(\alpha\)、\(0<\lambda\le\lambda_0\) 和目标一致。特别有 \(M_n\ll{\cal Z}_n\)。本上筛只在整数 \(q\) 上作 CRT，不需要假设真陈权自身在成长标签进程等分布。[同一 CRT 上权的端点细节](Chen39BAllAbsoluteBarrier.md#两条中心的低阶点费用)

## 完整首段的正余量

用 \(B_{\rm all}\) 原来的折叠权 \(w_q(d)\)，把首项 \(d=1\) 一同保留，记
\[
 A(q;D)=\sum_{\substack{d\mid m\\d\le D}}\mu(d)w_q(d).
\]
所有这里使用的 \(D\) 都远低于原 \(B_{\rm all}\) 的近端截点 \(q-H_Y\)。取 \(\lambda_0<1\)，则 \(z<y^2\)，故 \(A(q;z)=1-\sum_{r\ {\rm 标}}w_q(r)\)。原窗内 \(\log q,\log t\le L\)，两种总奇偶下都有 \(0\le w_q(r)\le1-\alpha\)。利用 \(h\le {\bf1}_{h\ge1}+\binom h2\)，得逐点保留下式。
\[
 A(q;z)\ \ge\ {\bf1}_{h=0}+\alpha{\bf1}_{h\ge1}-(1-\alpha)\binom h2 .
\]
故在式 (23) 的同一好目标上，
\[
 \sum_{\mathcal B_n} A(q;z)
       \ge \alpha M_n-(1-\alpha)E_2(n)
       \ge \tfrac12\alpha M_n                                                  \tag{3}
\]
只须将固定 \(\lambda\) 选到 \(C(2\log(1+\lambda))^2/2\) 小于式 (23) 同单位下界常数的 \(\alpha/4\) 倍，再取充分大的 \(X\)。因此 (3) 沿用 (23) 的幂次例外。

还可对 \(\alpha\) 一致地取固定正宽。把无标右库 \(F_\beta\subset F_\alpha\) 另作一次同参数真左转移。它的 \(h=0\) 真左点数至少 \(c_*(1+\lambda)^{-2}{\cal Z}_n\)，其中 \(c_*>0\) 与充分小的 \(\alpha\) 无关。并入这份预置右集的幂次例外后，由上述逐点式保留这一笔主量，扣除 \(E_2\)。只须 \(C(2\log(1+\lambda))^2/2<c_*/[4(1+\lambda_0)^2]\)，便有
\[
 \sum_{\mathcal B_n} A(q;z)\gg {\cal Z}_n\asymp M_n,                            \tag{3a}
\]
其中正比例常数及所选 \(\lambda\) 均可与充分小的固定 \(\alpha\) 无关。

若首段采用另一个 \(S_z=\sum_{d\mid m,d\le z}\mu(d)\log^2(z/d)\)，同一点的单标费用至多 \(\lambda^2(\log y)^2\)，所以
\[
 \sum_{\mathcal B_n} S_z/(\log y)^2
       \ge (1+2\lambda)M_n-\lambda^2 E_2(n).
\]
在 \({\cal Z}_n\) 单位上，这个另归一的双标误费是 \(O(\lambda^4)+o(1)\)。它不替代 (3) 的原折叠权。[原折叠权](../Chen39CenterDivisors.md#两中心素性对应的归一) · [另一短对数权](../astra-central/marked-loss-1203/PhysicalJointLambda2.md#可证明的短和同点退款及绝对值障碍)

## 原权的多标系数与三标费用

令
\[
 P_j(q)=\sum_{\substack{S\subseteq\{\text{实际标}\}\\|S|\le j}}
                            (-1)^{|S|}w_q\!\left(\prod_{r\in S}r\right).
\]
它使用原权与真正的整除标签。取 \(J\beta\le1/10\) 使这些项确在原保留范围。令 \(a=\log q,b=\log t\)，\(f_r=1-w_q(r)\)。若 \(\mu(m)=+1\)，令 \(g_{rs}=2\log r\log s/(ab)\)，若 \(\mu(m)=-1\)，令 \(g_{rs}=0\)。因 \(w_q\) 是 \(\log d\) 的二次或一次多项式，任意保留的标集合满足
\[
 w_q\!\left(\prod_{r\in S}r\right)=1-\sum_{r\in S}f_r+
                                               \sum_{\{r,s\}\subset S}g_{rs}.
\]
设 \(U_j(h)=\sum_{i=0}^j(-1)^i\binom hi\)，负阶取零。令 \(F=\sum_r f_r,\ G=\sum_{r<s}g_{rs}\)。按包含指定一枚或两枚标签换序，有精确式
\[
 P_j(q)=U_j(h)+F U_{j-1}(h-1)+G U_{j-2}(h-2),                                  \tag{4}
\]
其中没有标签或标签对的项直接置零。若 \(2\le j,\ h\le j\)，其值依 \(h=0,1,2,\ge3\) 分别为 \(1,f_r,g_{rs},0\)。若 \(h\ge j+1,\ j\ge2\)，则
\[
 P_j=(-1)^j\binom{h-1}{j}
    \left(1-\frac{jF}{h-1}+\frac{j(j-1)G}{(h-1)(h-2)}\right).                   \tag{5}
\]
对充分大的 \(X\)，有 \(f_r\le3\beta,\ g_{rs}\le3\beta^2\)。由 \(J\beta\le1/10\)，括号介于 \(1-\tfrac92 j\beta\) 与 \(1+\tfrac92(j\beta)^2\) 之间。于是偶阶 \(P_j\) 逐点非负，奇阶 \(j\ge3\) 的负部只在 \(h\ge j+1\) 出现，此时至多 \(2\binom{h-1}{j}\le2\binom h{j+1}\)。在三标截段 \(P_3\) 中，至多三枚标的配置均非负，负费只从四枚开始。式 (2) 对全真左库给
\[
 \sum_{\mathcal B_n}P_3\ge \alpha(M_n-E_2(n))-2E_4(n).
\]
这同样在固定充分小的 \(\lambda\) 下严格为正，三标负费为 \(O(\lambda^4{\cal Z}_n)+o({\cal Z}_n)\)。若采用 (3a) 的无标库，则三标截段也可用与 \(\alpha\) 无关的固定 \(\lambda\) 给出 \(\gg M_n\) 的正量。式 (4)–(5) 对其余 \(2\le j\le J\) 给出对应的 \(j+1\) 阶费用。

## 固定间隙子库上的完整三标截段

在全 \(\mathcal B_n\) 上，\(P_j\) 只取标乘积。要把它变成原权在 \(D_j=z^j\) 的**完整**截段，先在右库中预选满足 \(m\) 没有 \((z,D_j]\) 内素因子的点，再用同一真陈左端条件。所得 \(\mathcal B_{n,j}\subseteq\mathcal B_n\) 与前面取相同的物理窗和轮。取 \(j\lambda<1\)，则任何 \(j+1\) 枚标的积 \(>y^{j+1}>D_j\)，前 \(j\) 枚的积 \(\le D_j\)。因此在 \(\mathcal B_{n,j}\) 上 \(A(q;D_j)=P_j(q)\) 逐点成立。

将 \(D_j=X^{j\beta}\) 作为式 (23) 的更高固定右粗截止，可用同一真左转移，只须预取 \(\alpha\) 使 \(J(1+\lambda_0)\alpha\) 仍在原筛的低截止预算内。它给 \(\mathcal B_{n,j}\) 内 \(h=0\) 的点至少 \(c_*[j(1+\lambda)]^{-2}{\cal Z}_n\)。取相同 \(A=5\) 和 \(\gamma\)，只并入有限份预置右集的幂次例外。偶阶使用 (5) 的非负性，奇阶 \(j\ge3\) 从上述无标主量扣 \(2E_{j+1}\)。选定充分小的固定 \(\lambda\) 后，尤其有
\[
 \sum_{q\in\mathcal B_{n,3}} A(q;z^3)\gg {\cal Z}_n\asymp M_n .               \tag{6}
\]

可另外保住 \(\mathcal B_{n,j}\) 中真正有一枚标的正量。固定 \(r\in(y,z]\) 整除 \(q\)，将旧 (2) 的四右形低截止提高到 \(D_j\)，只移去 \(r\) 的禁根并指定 \(q\equiv0\pmod r\)。在单素 \(u\) 和反换三素积 \(v\) 的母列中，该类皆为单位。在同一个 \(r\) 上其余三右根自动避开，条件模型的乘数恰为 \((1/(r-1))/((r-4)/(r-1))=1/(r-4)\)。这正是旧 (9) 条件标记证明的一标情形。新增的低块和单标模数在原余量内，分拆有固定除数权，素数及三素积进程余项对标签合计为 \(O_A(XL^{-A})\)。右平方尾 \(O_\alpha(X/y+\sqrt X)\) 可在整数上统一扣除，可能出现的 \(r^2\mid q\) 也在其中。无其他 \(\le D_j\) 的标使实际 \(r\) 唯一。Mertens 给 \(\sum_{y<r\le z}(r-4)^{-1}=\log(1+\lambda)+o(1)\)，而 \(K_n(D_j)\asymp_J K_n(y)\)。故此预置右集的左低筛存量 \(\gg_J\log(1+\lambda)K_n(y)\)。再用真陈左转移，得到同批实际左端中独一标格有 \(\gg_J\log(1+\lambda){\cal Z}_n\) 个点，每点保留 \(A(q;D_j)=f_r\ge\alpha\)。这些点的所选中心可以直接用 \(r<q\) 判定为合数。[原条件标记与式 (9)](../astra-central/marked-loss-1203/PhysicalJointLambda2.md) · [三素积进程原引理](https://arxiv.org/pdf/1504.00533#page=10)

式 (3) 和 (3a) 是式 (23) 真左库存的完整首段。(6) 是同库存预置子库的完整三标截段，(4) 在全库存上只取标乘积。独一标的正量在完整折叠中由同一点的后来项抵消。要以 (3a) 直接得到 \(R(n)>0\)，只需在同一 \(\mathcal B_n\) 上证明精确剩余段的下界大于 \(-c{\cal Z}_n\)，其中 \(c\) 为已取的首段下界常数。若使用原 \(B_{\rm all}\) 的近端截断，则需正余量覆盖可求和的近端误差。式 (6) 也需自己那份子库的剩余段估计。全 \(B_{\rm all}\) 及预设总阶 21 库存的有号下界未由这些结果推出。

新部分为纸面证明。补充复算用正整数代入两种对数多项式，对 2,016 组标数和截阶逐项枚举，核对了式 (4)、低标层和符号界。另在 35 个原轮类抽查了 1,890 个带标 CRT 的六根及四根情形。
