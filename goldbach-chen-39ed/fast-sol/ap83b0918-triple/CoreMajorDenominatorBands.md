# 39ed 仅 \(u\) 为主频时的高素分母带

## 真实权和低素数模型

沿用共同物理窗 \(I=(L,U]\)、\(H=U-L\asymp X\) 及原主弧的
\(Q\asymp(\log X)^{12}\), 半宽 \(\Delta\asymp Q/X\)。
记两支真差六对权为
\[
 b_A(u)=w(5u-8)w(5u-2),\qquad
 b_B(u)=w(5u-2)w(5u+4),\qquad
 W_i=\sum_{u\in I}b_i(u),
\]
其中 \(w(n)=1_{\mathbb P}(n)\log n\)。使用真实联合容量 \(W_A+W_B\ll X\)。
以下估计保留原窗中的两个真素，A、B 的常数可统一。
[真差六联合容量](../../../tools/Chen39PhysicalZeroAudit.md)

\(u\) 主频的分母 \(q\) 上，汇总所有约分分子后得到
\[
 A_q(u)=\frac{\mu(q)c_q(u)}{\varphi(q)},\qquad
 A_p(u)=
 \begin{cases}-1,&p\mid u,\\[2pt](p-1)^{-1},&p\nmid u.\end{cases}
\]
只需平方自由 \(q\)，此时 \(A_q=\prod_{p\mid q}A_p\)。设
\(\mathcal D\subseteq\{1,\ldots,Q\}\) 是任意平方自由分母子族，
\(G_{\mathcal D}(u)=\sum_{q\in\mathcal D}A_q(u)\)。
在模 \(P_Q=\prod_{p\le Q}p\) 的均匀模型上，令 \(\delta_Q\) 指示两条
对手素数式均避开所有 \(p\le Q\) 的根。条件于 \(\delta_Q=1\) 后，
局部剩余类仍按 CRT 独立。记
\[
 m_p=\mathbb E(A_p\mid\delta_Q=1),\qquad
 v_p=\mathbb E(A_p^2\mid\delta_Q=1),\qquad
 M_2(\mathcal D)=\mathbb E(G_{\mathcal D}^2\mid\delta_Q=1).
\]
这两个真差六分支有同样的 \(m_p,v_p\)。
模 2 的允许类为 1，模 3 为 0,2，模 5 五个类都允许。
对 \(p\ge7\)，两个禁根互异且均非零，条件下 \(u\equiv0\bmod p\) 的概率为 \(1/(p-2)\)。
故
\[
 (m_2,v_2)=(1,1),\quad (m_3,v_3)=(-1/4,5/8),\quad (m_5,v_5)=(0,1/4),
\]
而对 \(p\ge7\) 有
\[
 m_p=-\frac{2}{(p-1)(p-2)},\qquad
 v_p=\frac1{p-2}+\frac{p-3}{(p-2)(p-1)^2}=\frac1p+O(p^{-2}).
\]
相乘与独立性给
\(\mathbb E(A_qA_r\mid\delta_Q=1)=\prod_{p\mid(qr/(q,r)^2)}m_p\prod_{p\mid(q,r)}v_p\)。
特别地，每个 \(\mathcal D\) 均有
\[
 M_2(\mathcal D)\le \prod_{p\le Q}(1+2|m_p|+v_p)\ll\log(2Q).
\]

## 从低模型到真素对的统一二阶矩

对任何实子区间 \(J\subset I\)，记其长度 \(Y\)。对每个固定 \(B>0\)，
足够大的 \(X\) 后一致于 \(J,\mathcal D,i\in\{A,B\}\)，有
\[
 \boxed{\ 
 \sum_{u\in J\cap\mathbb Z} b_i(u)G_{\mathcal D}(u)^2
  \ll_B Y\bigl(M_2(\mathcal D)+Q^{-B}\bigr)+X^{1/6}.\ }                 \tag{1}
\]
证明中 \(P_Q\) 只用于均匀有限模型。实际整数计数的模数来自显式短展开。

具体取偶数 \(K=2\lceil\log(2Q)\rceil\)，令 \(N_i(u)\) 为该支两条
对手式的乘积，使用低素数 Bonferroni 上权
\[
 U_K(u)=\sum_{\substack{d\mid P_Q\\\omega(d)\le K}}
                  \mu(d)\,1_{d\mid N_i(u)}.
\]
有 \(U_K\ge\delta_Q\ge0\)。设 \(s_Q=\sum_{p\le Q}\rho_i(p)/p\)，
其中 \(\rho_i(p)\) 为两式根数。低模型中 \(s_Q=O(\log\log(3Q))\)。
由相邻的奇偶截断和 CRT，
\[
 0\le\mathbb E(U_K-\delta_Q)
    \le \frac{s_Q^{K+1}}{(K+1)!}
    \ll_C Q^{-C}\quad\text{对任意固定 }C>0.
\]
最后一步由 \(K\asymp\log Q\) 和 \(s_Q/K=O(\log\log Q/\log Q)\)。
又 \(\lvert G_{\mathcal D}\rvert\le Q\)，所以
\[
 \mathbb E(G_{\mathcal D}^2U_K)
 \le V_{\rm lo}M_2(\mathcal D)+O_C(Q^{-C}),\qquad
 V_{\rm lo}=\mathbb P(\delta_Q=1)\asymp(\log Q)^{-2},
\]
其中已把 Bonferroni 误差的指数提高两个单位。

高段取 \(z=X^{1/1024}\)，素数只在 \(Q<p<z\) 中。
对由这些素数构成的平方自由 \(h\)，固定
\(h\mid N_i(u)\) 有 \(2^{\omega(h)}\) 个高根。
把 \(G_{\mathcal D}^2U_K\) 展成三重和。每项来自
\(q,r\le Q\) 和低标记 \(d\le Q^K\)，周期
\(D_0=\operatorname{lcm}(q,r,d)\le Q^{K+2}\)，并且 \((D_0,h)=1\)。
该周期权绝对值至多 1。逐 \(D_0\) 个剩余类与高根拼 CRT，
该项在 \(J\) 的真整数和等于长度 \(Y\) 乘高局部密度和低模型均值，
绝对余项为 \(O(2^{\omega(h)}D_0)\)。
所有展开项至多 \(Q^{K+2}\)，故整行有
\[
 \sum_{\substack{u\in J\cap\mathbb Z\\h\mid N_i(u)}}G_{\mathcal D}(u)^2U_K(u)
 = Y\frac{2^{\omega(h)}}h\,\mathbb E(G_{\mathcal D}^2U_K)
                  +O\bigl(2^{\omega(h)}Q^{2K+4}\bigr).
\]
区间计数的余项与 \(Y\) 无关，因此允许任意短的 \(J\)。

以 \(G_{\mathcal D}^2U_K\) 为非负底权应用高段基本引理。
该有限底权为非负有理数，可统一乘分母视为重数，最后除回。
取固定筛深 \(128\)，只需 \(h<z^{128}=X^{1/8}\)。
误差和为 \(O(X^{1/8}(\log X)Q^{2K+4})\)，因为
\(2^{\omega(h)}\le\tau(h)\)。密度
\(V_{\rm hi}=\prod_{Q<p<z}(1-2/p)\asymp(\log Q/\log X)^2\)。
两枚真素 \(\asymp X\)，因此其 \(z\) 以下全部低高筛根均避开。
以 \((\log X)^2\) 恢复真素权，再吸收
\(Q^{2K+4}(\log X)^3=\exp(O((\log\log X)^2))\le X^{1/24}\)，得到 (1)。
这一转移使用的是正的上筛和 CRT 整数计数。
[高段基本引理及绝对余项](https://arxiv.org/pdf/1504.00533#page=4)

取全分母族可得原物理窗的新界
\[
 \sum_{u\in I}(b_A(u)+b_B(u))G_{\mathcal D}(u)^2\ll X\log Q .
\]
联合 \(W_A+W_B\ll X\)，一阶绝对矩至多 \(O(X\sqrt{\log Q})\)。
若整个 \(u\) 恰一主频积分超过 \(-\sigma H\) 至少 \(\eta X\)，
原投影公式和 Cauchy–Schwarz 现迫使该支的真差六数量
\[
 \gg \frac{\eta^2 X}{(\log X)^2\log Q}.
\]
这把旧必要条件中的 \((\log Q)^5\) 降到 \(\log Q\)。
[恰一主频的投影与支持计数](OneMajorProjection.md)

## 高素因子分母带的绝对 \(o(X)\)

设 \(2\le M\le Q^{1/3}\)，取任意子族
\[
 \mathcal D\subseteq
\]
每个分母唯一写成 \(q=pm\)，\(p>Q/M\) 素、\(m\le M<p\)。
于是 \(G_{\mathcal D}=\sum_{Q/M<p\le Q}A_pG_p\)，
其中 \(G_p\) 是不含该大素数的相应余因子和，所有余因子均 \(\le M\)。
在低模型下所有大素数坐标与余因子独立。
由上一节局部乘积，对任何 \(p,p'\) 有
\(\lvert\mathbb E(G_pG_{p'}\mid\delta_Q=1)\rvert\ll\log(2M)\)。
区分大素相同与互异得到
\[
 \begin{aligned}
 M_2(\mathcal D)
 &\ll \log(2M)\left(\sum_{Q/M<p\le Q} v_p+
                         \left(\sum_{Q/M<p\le Q}|m_p|\right)^2\right)\\
 &\ll \frac{(\log(2M))^2}{\log Q}+\log(2M)\frac{M^2}{Q^2}.
 \end{aligned}
\]
这里第一项由区间素数倒数和
\(\sum_{Q/M<p\le Q}1/p\ll(1+\log M)/\log Q\)，
第二项可直接按 \(\sum_{n>Q/M}1/n^2\ll M/Q\) 估计。
[区间素数倒数和](../ChenPrimeBandHarmonics.lean#L106)

将此式代回 (1)，对联合 \(W_A+W_B\) 作 Cauchy–Schwarz，有
\[
 \sum_{u\in I}(b_A(u)+b_B(u))|G_{\mathcal D}(u)|
 \ll X\frac{\log(2M)}{\sqrt{\log Q}}
       +X\frac M Q\sqrt{\log(2M)}+X^{7/12}.
\]
取 \(\log M=o(\sqrt{\log Q})\)，这对任意上述子族统一为 \(o(X)\)。
例如 \(M=\exp((\log Q)^{1/3})\) 给首项 \(O(X(\log Q)^{-1/6})\)。

回到频率。设 \(E_i(\mathcal D)\) 是仅 \(u\) 频率在原主弧、其约分分母在
\(\mathcal D\)、另外两个频率均在原小弧的有符号积分。
扩大横频到整个圆周后，单轴展开给
\[
 P_i(\mathcal D)
   =\sum_{u\in I} b_i(u)G_{\mathcal D}(u)D_\Delta(u)+o(X),\qquad
 D_\Delta(u)=\int_{-\Delta}^{\Delta}\int_L^U e(\beta(x-u))\,dx\,d\beta .
\]
展开误差对任意子族同一，因为逐弧误差可以在完整主弧上取绝对值。
\(D_\Delta(u)\) 在 \(I\) 上一致有界，所以高素分母带这里直接付 \(o(X)\)。
其三主频交集主项也为 \(o(X)\)，因为完整分母组的共同分母至少为
\(q>Q/M\)，可用旧分组绝对尾界。指定 \(u\) 频的分母子族保持各组分子完整，
旧两主频交集的 \(o(X)\) 也逐个指定的主频对一致。因此 \(E_i(\mathcal D)=o(X)\)。
所有这些积分是实数。按每个完整分母的贡献的正负选两个子族，
可加强为两支均有
\[
 \boxed{\ \sum_{\substack{q\le Q\\P^+(q)>Q/M}}
            |E_i(\{q\})|=o(X)\quad(\log M=o(\sqrt{\log Q})).\ }
\]
非平方自由 \(q\) 的单轴主系数为零，其展开误差也对任意子族一致适用。
这里的绝对值在汇总同一分母的分子之后取。
[旧中心分组与补区误差](MajorBoxNormalization.md#L112)

## 固定低分母的实际符号

令 \(W_i(p)=\sum_{u\in I,\ p\mid u}b_i(u)\)。
固定 \(q\) 的三主频模型，在 \(u\) 分母固定后对其余两个分母求和，
系数为 \(\sigma_{5,6}\prod_{p\mid q}m_p\)。
这是因为在每个素数，固定 \(u\) 频率是否为零后，
归一化的其余两个谱的局部平均等于两式密度乘 \(1\) 或 \(m_p\)。
组内局部反演给这个平均，有关的截断尾已绝对可和。
固定分母时可按 (1) 取任意短的两条端点带，将 \(D_\Delta\) 换为 1，
内部误差用 Si 的尾和 \(W_i\ll X\)。
因此有实际有限公式
\[
 E_i(\{2\})=W_i-\sigma_{5,6}H+o(X),\qquad
 E_i(\{5\})=\frac{W_i-5W_i(5)}4+o(X).
\]
第一式用真对手素数使 \(u\) 必为奇数。第二式对应 \(m_5=0\)，
它的 \(o(X)\) 等价于真实双素权在 \(u\equiv0\bmod5\) 的份额为 \(1/5\) 至 \(o(X)\)。
在物理起点 \(q_i\) 上，这个子集是 A 支 \(q_A\equiv17\bmod25\)
和 B 支 \(q_B\equiv23\bmod25\)。
同样，完整分母小组 \(\{1,3\}\) 的有符号值为
\[
 E_i(\{1,3\})=\frac32\bigl(W_i-W_i(3)\bigr)-\frac34\sigma_{5,6}H+o(X).
\]
这个固定子组的负预算至多 \(3\sigma_{5,6}H/4+o(X)\)。
联合总容量没有给出 \(W_i(5)\) 与 \(W_i\) 的相对分配；
其它分母带的带符号 CRT 余项仍是整个恰一主频区下界所缺的量。
