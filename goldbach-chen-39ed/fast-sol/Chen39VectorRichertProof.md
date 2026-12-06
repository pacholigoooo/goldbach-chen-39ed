# 39ed 困难行的双层加权筛

固定 \(0<\eta\le 1/100\)，令 \(a=1/4-\eta\)。存在仅依赖 \(\eta\) 的 \(\kappa,c>0\)，使得对每个充分大的 \(X\) 和每个原窗口中的目标 \(n\equiv1,4\pmod 5\)，至少有 \(cX/(\log X)^6\) 个不同的 \(q\) 满足以下条件。

- \(p=n-q\) 与 \(q\) 均在原 Chen 筛的物理区间，\(q=5u-8\)，其中 \(u\equiv11\pmod{30}\) 为真素数。因而 \(q+8=5u\) 为平方自由半素数。
- \(q,q+2,p,p+2\) 的所有素因子均大于 \(X^\kappa\)。
- \(t=q+6\) 平方自由，至多有三个素因子，且每个素因子均大于 \(X^a\)。

原窗口及 wheel 的接入使用 \(u\in J_X=(\lfloor X/6\rfloor,\lfloor7X/40\rfloor]\)。对原窗口的每个 \(n\)，该区间给出所需的 \(p,q\) 物理范围。\(q,q+2,t,p,p+2\) 全是模 \(30\) 的单位，\(0<t\le X\)。[物理窗口和固定 wheel](Chen39CofactorPrimeSieve.lean#L17)

## 局部密度和分布级别

取 \(w=X^\kappa,\ z=X^a,\ y=X^b\)，其中 \(b=1/4+3\eta/4\) 且 \(0<\kappa<a\)。小块 \(A\) 在 \(7\le\ell\le w\) 筛全部五式，大块 \(T\) 在 \(w<\ell\le z\) 只筛 \(t\)。令 \(I_A,I_T\) 为这两个指示函数。对素数 \(\ell\ge7\)，在 \(5u\bmod\ell\) 中四个粗糙度条件的禁根为 \(8,6,n+8,n+10\)，\(t\) 的禁根为 \(2\)。只在非零类中计数。若四根的非零并集大小为 \(\rho_4\)，则五根并集大小是

\[
 \rho_5=\rho_4+1-\mathbf1_{\ell\mid(n+6)(n+8)}.
\]

因此四式已经通过时，\(t\) 的额外禁根密度是 \((1-\mathbf1_{\ell\mid(n+6)(n+8)})/(\ell-1-\rho_4)\)。小块使用五根并集的实际密度 \(g_A(\ell)=\rho_5/(\ell-1)\)。大块和附加标记素数使用 \(g_T(\ell)=1/(\ell-1)\)。两个素集互斥，CRT 给出精确的乘积模型。 [合并根集及其上界](Chen39CofactorPrimeSieve.lean#L51) · [Lean 重根判别](Chen39VectorRichertConstants.lean#L180)

记 \(V_A=\prod_{7\le\ell\le w}(1-g_A(\ell))\)，\(V_T=\prod_{w<\ell\le z}(1-g_T(\ell))\)。所有局部因子为正，因为 \(0\le\rho_5\le5<\ell-1\)。Mertens 乘积公式给出小块的一致五维条件和 \(V_A\gg(\log w)^{-5}\)。逐项使用 \(1-5/(\ell-1)=(1-1/\ell)^5(1+O(\ell^{-2}))\) 即可。类似地，\(V_T\sim\log w/\log z\)，并有一致的一维条件，因为 \(1-1/(\ell-1)=(1-1/\ell)(1+O(\ell^{-2}))\)。把区间外的密度置零只会改善一维 Mertens 上界。于是 \(V_A V_T\gg_{\eta,\kappa}(\log X)^{-5}\)。

记 \(M=|J_X|/\varphi(30)\asymp X\)。对每个 \(u\in J_X\)，取 \(v(u)=\log u\) 若 \(u\) 是 \(11\bmod30\) 的真素数，否则 \(v(u)=0\)。对平方自由模数 \(d=d_A d_T\) 或 \(d=r d_A d_T\)，\(d_A\) 和 \(d_T\) 分别由两块素数构成，标记 \(r\in(z,y)\) 为素数。相应的除数和有主项 \(M g_A(d_A)g_T(d_T)\)，标记时额外乘 \(1/(r-1)\)。CRT 中至多有 \(5^{\omega(d)}\) 个约化类，模 \(30d\)。令 \(E(30d)\) 为两个区间端点的 BV 最大类误差之和。逐项误差 \(R_n(d)\) 满足

\[
 |R_n(d)|\ll 5^{\omega(d)}\bigl(E(30d)+\sqrt X\log X\bigr).
\]

对任何固定 \(\delta<1/2\)，在 \(d\le X^\delta\) 的实际支撑上有 \(\sum_d|R_n(d)|\ll_B X(\log X)^{-B}\)，对目标 \(n\) 一致。固定因子 \(30\) 与端点约为 \(X/6,7X/40\) 的缩放通过在 \(\delta\) 和 \(1/2\) 之间留一个固定指数吸收。这里由约化类的平凡界有 \(E(30d)\ll X\log X\,2^{\omega(d)}/d\)，所以 \(\sum_d25^{\omega(d)}E(30d)\ll X(1+\log X)^{51}\)。对 \(5^{\omega(d)}E(30d)\) 使用 Cauchy–Schwarz，把 BV 的对数节省取足够大。素数幂的修正和为 \(O(X^{1/2+\delta}(1+\log X)^5)\)，用到平方自由 \(d\) 上 \(5^{\omega(d)}=\tau_5(d)\)、\(50^{\omega(d)}=\tau_{50}(d)\)。[官仓亚半次 BV](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/RoughFifthMass.lean#L43576) · [真素权逐类误差](Chen39CofactorPrimeSieve.lean#L193)

选取以下固定指数。

\[
 d_t=a+b=1/2-\eta/4,\qquad d_A^*=\eta/16,\qquad
 d_t'=d_t+\eta/64,\qquad \delta=1/2-\eta/8.
\]

小块筛权的级别是 \(X^{d_A^*}\)，基本大块线性筛使用 \(X^{d_t}\)。标记 \(r\) 的残余线性级别可取 \(X^{d_t'}/r\)，因为 \(d_t'+d_A^*=1/2-11\eta/64<\delta\)。每个未标记模数 \(d_A d_T\) 唯一拆分，标记模数中的唯一 \(>z\) 素因子是 \(r\)。故所有标记同时求和也只支付一次绝对 BV 误差。 [Lean 级别不等式](Chen39VectorRichertConstants.lean#L73) · [模数唯一拆分](Chen39NonuniformCofactor.lean)

## 线性上下筛的主项

用筛基本引理选小块除数权，得到 \(A^-\le I_A\le A^+\)，系数绝对值至多 1，支撑级别 \(X^{d_A^*}\)。其模型质量 \(M_A^\pm=\sum_{d_A}\lambda_A^\pm(d_A)g_A(d_A)\) 满足 \(|M_A^\pm-V_A|\le\varepsilon_A V_A\)，其中可通过固定足够小的 \(\kappa\) 任意减小 \(\varepsilon_A\)。对独立禁根事件取期望的点态不等式给出 \(M_A^+\ge V_A\)，\(0\le M_A^+-M_A^-\le2\varepsilon_A V_A\)。这里是统一五维基本引理，维数条件中的常数与 \(n\) 无关。 [Koukoulopoulos，第 19.1 定理](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf#page=206)

有点态下界 \(I_AI_T\ge A^+I_T-(A^+-A^-)I_T\)。其中 \(A^+\) 和 \(A^+-A^-\) 均非负。前一项应用线性下筛，后一项应用线性上筛。标记的上界使用 \(\mathbf1_{r\mid t}I_AI_T\le \mathbf1_{r\mid t}A^+I_T\)。线性筛参数为 \(s_0=d_t/a\in(2,3)\) 和 \(s_r=(d_t'-h)/a\in(1,3)\)，\(h=\log r/\log X\)。归一化为除以 \(2e^\gamma\) 后，使用

\[
 f_0=\frac{a}{a+b}\log(b/a),\qquad
 F_0=\frac{a}{a+b},\qquad \frac{F(s_r)}{2e^\gamma}=\frac{a}{d_t'-h}\le\frac{a}{d_t-h}.
\]

可直接采用以相对余项陈述的线性筛。把所筛序列推到 \(t\) 的仅含大块素因子的部分。这样来自大块素集以外的除数在实际和模型中的质量都为零。标记指数 \(h\in[a,b]\) 可切成固定宽度至多 \(\eta/128\) 的有限区间，对每段以上端 \(h_+\) 代替 \(h\) 来设置残余级别 \(X^{d_t'-h_+}\)。它仍大于 \(X^{d_t-h}\)，线性上筛参数仍严格位于 \((1,3)\)。同一大块约定可用筛截止 \(z+1/2\) 实现，令线性筛密度在大块以外为零，参数因此只有 \(o(1)\) 的变化。有限网格和统一 Mertens 常数给出一致的线性筛误差。

余项总和为 \(O_B(X(\log X)^{-B})\)。若单项模型质量 \(M_*\) 对应的绝对误差和 \(E_*\) 大于 \(M_* /(\log X)^{100}\)，则直接用该非负序列的总质量 \(M_*+O(E_*)\ll (1+(\log X)^{100})E_*\)。质量小于 1 的未标记差权也可直接估计。提高 \(B\) 后这些例外可忽略。 [Matomäki–Zúñiga-Alterman，定义 2.4 和引理 2.5](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/986429394BA969687D48224E177E2F1C/S0305004125000258a.pdf/weighted_sieves_with_switching.pdf#page=6)

取 \(\lambda=5\eta/(2b)\)。同一 \(u\) 的 Richert 权为

\[
 W(t)=1-\lambda^{-1}\!\sum_{z<r<y,\ r\mid t}\left(1-\frac{\log r}{b\log X}\right).
\]

对平滑函数在固定指数区间使用素数倒数和的 Mertens 公式及分部求和。上面标记损失主项除以 \(2e^\gamma M V_AV_T\) 后，至多为 \((1+\varepsilon_A)I/\lambda+o(1)\)，这里

\[
 I=\int_a^b \frac{1-h/b}{h}\frac{a}{a+b-h}\,dh
   =\frac{b-a}{b}\,f_0,\qquad I/\lambda=\tfrac7{10}f_0.
\]

分式分解使用 \((b-h)/(h(a+b-h))=(b/(a+b))/h-(a/(a+b))/(a+b-h)\)。两个倒数积分由换元 \(h\mapsto a+b-h\) 相等。基本下界扣标记后，归一化质量至少为 \(f_0-2\varepsilon_A F_0-(1+\varepsilon_A)\tfrac7{10}f_0-o(1)\)。固定 \(\kappa\) 足够小，使 \(\varepsilon_A(F_0+f_0)\le f_0/40\)，其下界为 \(f_0/4-o(1)>0\)。 [Lean 积分、有限分拆和正差](Chen39VectorRichertConstants.lean)

## 素因子个数

在通过两块筛的同一 \(u\) 上，若 \(t\) 平方自由且 \(\Omega(t)\ge4\)，标记和至少为 \(\Omega(t)-\log t/(b\log X)\ge4-1/b\)。这是把所有素因子的 \(1-\log r/(b\log X)\) 相加，再去掉 \(r\ge y\) 的非正项。由于 \(\lambda<4-1/b\)，此时 \(W(t)\le0\)。平方因子只可能为 \(r^2\) 且 \(r>z\)。在 \(t\le X\) 内这样的整数至多 \(X\sum_{r>z}r^{-2}\ll X/z\) 个，且 \(u\mapsto t\) 为单射。用 \(W(t)\le1\) 与 \(v(u)\le\log X\)，去掉平方因子损失 \(O(X\log X/z)\)。所余加权质量 \(\gg X/(\log X)^5\) 因而给出开头的计数。 [同一 \(u\) 的 Richert 权与计数](Chen39NonuniformCofactor.lean)

该计数保证 \(\Omega(q+6)\le3\) 与 \(q+8=5u\) 同时成立。要得到 \(\Omega(q+6)\le2\)，这组参数的逐点条件需要 \(\lambda\le3-1/b\)，而 \(b<1/3\)。完整 39ed 还需要 \(q+6\) 真素以及两个原加数的 Chen 性质。以上 Lean 文件核验有限接口与常数，解析主项使用上列经典筛定理和官仓 BV。
