# 39ed 三标记负项的同窗有号比较

沿用 \(I=(L,U]\)、\(U-L=X/120+O(1)\)、\(P\asymp(\log X)^{12}\) 和 \(\lambda=\log P\)。记 \(w(t)=\mathbf1_{\mathbb P}(t)\log t\)，
\[
 b_A(u)=w(5u-8)w(5u-2),\qquad b_B(u)=w(5u-2)w(5u+4),\qquad b=b_A+b_B .
\]
以下全部真权求和在 \(u\in I\) 上进行。\(K_P=\sum_{d\le P}\mu(d)c_d(u)/\varphi(d)\) 是已有的原硬主弧投影核。轮模近似、原窗还原及 A/B 去重沿用 [上一轮比较](NegativeTailComparison.md)。

## 硬核的四标记正区与五标记符号

设 \(D(u)=\prod_{p\le P,\ p\mid u}p\)，其各标记的指数为 \(x_p=\log p/\lambda\)。对 \(k=\omega(D)\le5\) 定义
\[
 F_{\mathbf x}(t)=\sum_{S\subseteq\{1,\ldots,k\}}(-1)^{|S|}
            (t-\textstyle\sum_{j\in S}x_j)_+ .
\]
则一致地有
\[
 K_P(u)=\frac{\varphi(D)}D\,\lambda F_{\mathbf x}(1)+O_5(1).                 \tag{1}
\]
证明是先按 \(d\) 的标记素因子拆分核，得到
\[
 K_P(u)=\sum_{l\mid D}\mu(l)\,A_D(P/l),\qquad
 A_D(Y)=\sum_{\substack{m\le Y\\(m,D)=1}}\frac{\mu^2(m)}{\varphi(m)} .
\]
把 \(A_D\) 的系数与 \(1/n\) 作狄利克雷卷积。未排除的素数 \(p\) 的修正系数在 \(p,p^2\) 处为 \(1/(p(p-1)),-1/(p(p-1))\)；排除的素数在 \(p\) 处为 \(-1/p\)。其它正幂均为零。修正的绝对 \(n^{1/4}\) 矩对 \(\omega(D)\le5\) 一致有界，系数和为 \(\varphi(D)/D\)。和谐级数估计给 \(A_D(Y)=(\varphi(D)/D)(\log Y)_++O_5(1)\)，亦适用于 \(Y<1\)。

称 \(\mathcal M=[.52,.55]\) 为标记指数带。至少两枚标记的指数在 \(\mathcal M\) 时，任何两枚带内标记的积都超过 \(P\)。令
\[
 B_{c,d}(t)=(t)_+-(t-c)_+-(t-d)_++(t-c-d)_+ .
\]
对于 \(0\le c\le d\le1\)，有 \(B_{c,d}\ge0\)、\(B_{c,d}(1)=(c+d-1)_+\)；若 \(0\le t\le d\)，则 \(B_{c,d}(t)=\min(t,c)\)。若 \(a_1,\ldots,a_m\in\mathcal M\)，再加两枚指数 \(c,d\)，配对标记子集给
\[
 F_{a_1,\ldots,a_m,c,d}(1)=B_{c,d}(1)-\sum_{j=1}^m B_{c,d}(1-a_j),
 \qquad
 \boxed{\ (F_{a_1,\ldots,a_m,c,d}(1))_+
       =\big(c+d-1-\textstyle\sum_j(1-a_j)\big)_+\ }.                        \tag{2}
\]
为证后式，当 \(c+d\le1\) 时两边都为零。若 \(c+d>1\)，则 \(d>1/2>1-a_j\)，所有扣项等于 \(\min(c,1-a_j)\)。若至少有一个 \(1-a_j>c\)，其一项已抵掉至多为 \(c\) 的基线，线性式同样非正。若所有 \(1-a_j\le c\)，每项直接展开。

- 恰四标记且至少两枚在 \(\mathcal M\) 时，正部精确为 \((a_1+a_2+c+d-3)_+\)。要出现正主项，另外两枚必须各自满足 \(c,d>.9\)。权重至多 \(a_1+a_2-1\le .10\)。
- 恰五标记且至少三枚在 \(\mathcal M\) 时，式 (2) 为零。
- 对三枚带内标记和一枚任意的额外标记 \(c\)，还有 \(F_{a_1,a_2,a_3,c}(1)\le -(7/20)c\)。三枚带内的 \(F_{\boldsymbol a}(t)=t-\sum_j(t-a_j)_+\) 在 \([0,1]\) 凹，\(F_{\boldsymbol a}(0)=0\)，\(F_{\boldsymbol a}(1)=\sum_j a_j-2\le-7/20\)。故 \(F_{\boldsymbol a,c}(1)=F_{\boldsymbol a}(1)-F_{\boldsymbol a}(1-c)\le cF_{\boldsymbol a}(1)\)。

低素数允许类模型 \(\mathbb P_*\) 下，标记概率分别为 \(\theta_2=0,\theta_3=1/2,\theta_5=1/5,\theta_p=1/(p-2)\)（\(p\ge7\)），相互独立。\(V=\prod_{p\le P}(1-\theta_p)\asymp1/\lambda\)，比值 \(\theta_p/(1-\theta_p)\) 的总和为 \(O(1+\log\lambda)\)。因此 \(\mathbb P_*(\omega(D)\le5)\ll(1+\log\lambda)^5/\lambda\)。用已有真权上筛，式 (1) 的逐点剩余在这些集合上总计 \(o(X)\)。特别是，**真 A/B 权下至少保留三枚原带内标记的四标记和五标记两类，正贡献合计为 \(o(X)\)**。在这类四标记点的任一真权子集 \(A\) 上，若 \(r(u)\) 是所选三枚之外的一枚标记，还有实际有号上界
\[
  \sum_{u\in I\cap A} b(u)K_P(u)
  \ \le\ -\frac7{20}\sum_{u\in I\cap A}b(u)\frac{\varphi(D(u))}{D(u)}\log r(u)+o(X).
\]
[已有真权上筛](Chen39CentralNegativeTail.md)

[正部公式、四标记必要条件、五标记符号的 Lean 验证](source/Chen39ThreeMarkSigned.lean)

## 半额抵扣需要的实际质量

用 \(S\) 记全部 \(p\le P\) 的标记集合。定义非负测试
\[
\begin{split}
 f_2(S)&=\sum_{p\in S}x_p-1 &&\text{恰两枚且都在 }\mathcal M,\\
 g_3(S)&=2-\sum_{p\in S}x_p &&\text{恰三枚且都在 }\mathcal M,\\
 f_4(S)&=(\sum_{p\in S}x_p-3)_+ &&\text{恰四枚且至少两枚在 }\mathcal M .
\end{split}
\]
每个测试在所列条件外取零。令 \(T_2,T_3\) 分别是前两项的支撑，\(T_4^+\) 是 \(f_4>0\) 的集合，\(W_j=\sum_{I\cap T_j}b\)（第四项用 \(T_4^+\)）。定义 \(C_2,C_4\) 为相应集合上 \(b(K_P)_+\) 的和，定义 \(D_3=\sum_{I\cap T_3}b(-K_P)_+\)。
式 (1) 在非零测试的标记上有 \(\varphi(D)/D=1+O(P^{-.52})\)。三量可分别换为 \(\lambda\sum b f_2,\lambda\sum b f_4,\lambda\sum b g_3\)，误差 \(o(X)\)。尤其在目标 \(C_2+C_4\ge D_3/2-o(X)\) 上有以下可核验的质量门槛：
\[
 \begin{array}{ll}
 W_2\ge (11/2) W_3-o(X/\lambda) &\Longrightarrow\quad C_2+C_4\ge D_3/2-o(X),\\
 C_2+C_4\ge D_3/2-o(X)&\Longrightarrow\quad W_2+W_4\ge(7/4)W_3-o(X/\lambda).
 \end{array}                                                               \tag{3}
\]
这里用到 \(1/25\le f_2\le1/10\)、\(7/20\le g_3\le11/25\)、\(0\le f_4\le1/10\)。两支可同时计入；由共同三素上筛，改用 \(\max(b_A,b_B)\) 时三个测试的改变量均为 \(O(X\lambda/\log X)=o(X)\)。在这笔抵扣之外出现的正项可用于其余预算。

若 \(W_3\gg X/\lambda\)，达到半额抵扣的这两块真实正区至少给出 \(\gg X/(\lambda\log^2 X)\) 个差六素数对，因每个 \(u\) 的 \(b\le2\log^2(5U+4)\)。允许所有标记数时，同一必要计数也成立：若所取正区 \(A\) 支付了 \(cX\)，则 \((cX)^2\le(\sum_A b)(\sum_I b K_P^2)\ll (\sum_A b)X\lambda\)。当 \(W_3=o(X/\lambda)\) 时三标项本身为 \(o(X)\)。所以单纯的相对命题无须预先假定固定差六下界。

## 压到一个有符号短模数相关

令 \(F=f_2+f_4-\tfrac12 g_3\)。令 \(L_1=\lceil40\log(2\lambda)\rceil\)。\(\mathcal Q(d)\) 表示 \(d\) 的不同素因子集合。对于平方自由 \(d\)，若 \(P^+(d)\le P,\ \omega(d)\le L_1\)，定义
\[
 \alpha_P(d)=(-1)^{\omega(d)}
 \left[
 \sum_{\substack{S\subseteq\mathcal Q(d)\\|S|=2}} f_2(S)
 +\sum_{\substack{S\subseteq\mathcal Q(d)\\|S|=4}} f_4(S)
 +\frac12\sum_{\substack{S\subseteq\mathcal Q(d)\\|S|=3}}g_3(S)
 \right];
\]
其它系数为零，\(P^+(1)=1\)。写 \(C_i(d)=\sum_{u\in I,\ d\mid u}b_i(u)\)，\(C=C_A+C_B\)。有
\[
 \boxed{\quad
  C_2+C_4-\tfrac12D_3
     =\lambda\sum_{d\le P^{L_1}}\alpha_P(d)C(d)+o(X).
 \quad}                                                                    \tag{4}
\]
左侧的 \(C_2,C_4\) 是标签计出的正质量，右侧的 \(C(d)\) 是同窗差六相关。模数 \(d\) 的上限只有
\( \exp(O((\log P)\log\log P))=X^{o(1)}\)。

证明式 (4) 时，对每个已选定标记集 \(S\) 用到总标签数 \(L_1\) 的 Bonferroni 展开排除所有额外标记，点态误差由总标签数 \(L_1+1\) 的一个乘积层控制。偶数标记的项取正，三标记项取负，故展到同一个 \(L_1\ge4\) 后三组系数**在每个模数上同号**，符号为 \((-1)^{\omega(d)}\)。偶 \(L_1\) 和奇 \(L_1\) 分别给整个有号测试的逐点上、下近似。

误差层用真实上筛逐行
\[
  C_i(d)\ll X\prod_{p\mid d}\theta_p+O(X^{1-10^{-6}})
\]
（原 [模式转移](NegativeTailComparison.md#L15) 取 \(1_{d\mid u}\)）。总行数不超过 \(O(P^{L_1+1}(L_1+1)^4)=X^{o(1)}\)，故行余项和仍省幂。以 \(s=\sum_{p\le P}\theta_p\le 2\log(2\lambda)\) 和 \(k\in\{2,3,4\}\) 计模型误差，至多 \(O(X s^k s^{L_1+1-k}/(L_1+1-k)!)=O(X\lambda^{-8})\)。这个做法不对 Bonferroni 误差层施加不成立的点态 \(P^C\) 上界。模型自身也有同一近似，误差 \(O(\lambda^{-8})\)。

每一行所需的真实输入可无损改写为传统的固定移位和：
\[
 C_A(d)=\sum_{\substack{5L-8<t\le5U-8\\t\equiv-8\pmod{5d}}}w(t)w(t+6),
 \qquad
 C_B(d)=\sum_{\substack{5L-2<t\le5U-2\\t\equiv-2\pmod{5d}}}w(t)w(t+6).
\]
两行的移位都固定为 6，两个窗随两个仿射式分别移动。记
\[
 m_*(P)=\mathbb E_*F,\qquad
 \Delta(d)=C(d)-C(1)\prod_{p\mid d}\theta_p .
\]
代回 (4) 后，这两块正区要付半额的**准确单侧输入**是
\[
 \sum_{d\le P^{L_1}}\alpha_P(d)\Delta(d)
       \ \ge\ -C(1)m_*(P)-o(X/\lambda).                                    \tag{5}
\]
它只要求一条真实差六的有符号平均。完整的双素渐近或逐模数的双素分布会强得多。单列 AP PNT、小弧上界、对移动差平均的素数相关结果都没有给出 (5) 的固定差六相关。

## 允许类模型给出的裕量

写 \(\beta=\log(55/52)\)。模型下恰 \(j\) 枚带内标记且无其它标记的概率为
\[
   V\left(\frac{\beta^j}{j!}+o(1)\right).
\]
证明是对带内的比值 \(1/(p-3)\) 取初等对称多项式。Mertens 给比值总和 \(\beta+o(1)\)，重复下标的贡献消失。特别地 \(W_2/W_3\) 的**模型**比趋向 \(3/\beta>50\)。仅计两标记的正贡献，模型在半额扣项之后就有
\[
  m_*(P)\ \ge\ V\left(\frac{\beta^2}{50}-\frac{11\beta^3}{300}+o(1)\right)
            \ \ge\ \frac{\beta^2}{60}\,V
\]
对充分大 \(X\) 成立，因 \(0<\beta<3/52\)。这给一种有裕量的充分输入：若式 (5) 左边能达到
\(-(\beta^2/120)VC(1)-o(X/\lambda)\)，则式 (4) 的右边至少为
\((\beta^2/120)\lambda VC(1)-o(X)\)。

四标记正区在模型中的正贡献至多为两标记的 \(1/972+o(1)\) 倍。固定两枚带内指数 \(a,b\)，令 \(s=a+b-1\in[.04,.10]\)，写额外指数 \(c=1-y,d=1-z\)。Mertens 的指数测度为 \(dx/x\)，两枚额外素数的无序积分至多
\[
 \frac12\int_{y,z\ge0,\ y+z<s}\frac{s-y-z}{(1-y)(1-z)}\,dy\,dz
 \ \le\ \frac{s^3}{12(1-s)^2}\ \le\ \frac{s}{972}.
\]
两枚原带内标记的同一个积分权在分子和分母一致。这里的倍数仅用于允许类模型。

## 上筛、总质量和小模边际仍无法定号

下面在有限允许类概率模型中构造两组测度，检验现有上筛输入能否推出抵扣。取上一轮的增长轮模 \(M\) 和其归一核 \(\mathcal K_P\)。模型分为轮内和轮外独立坐标。令 \(G\) 是轮外至少有两枚短标签、且没有轮外标记除数靠近截止的事件。对应的模型估计如下。[上一轮 Ford 区间](NegativeTailComparison.md#L21)
\[
 \mathbb P_*(G)=1-o(1),\qquad \mathbb E_*(|\mathcal K_P|\mathbf1_G)=o(1),
 \qquad \mathbb E_*|K_P-\mathcal K_P|=o(1).
\]
设 \(R_j\) 表示轮外恰 \(j\) 枚标记且都在 \(\mathcal M\)，记 \(a=\mathbb P_*(G)\)、\(m_j=\mathbb P_*(R_j)\)。\(G,R_2,R_3\) 互不相交，且 \(m_j=O(\log(2z)/\lambda)=o(1)\)。在同一条件模型上取两组密度
\[
 f_-=\frac{1-m_3}{a}\mathbf1_G+\mathbf1_{R_3},\qquad
 f_+=\frac{1-m_2-m_3}{a}\mathbf1_G+\mathbf1_{R_2}+\mathbf1_{R_3}.
\]
积分都为 1，密度至多 \(1+o(1)\)，轮内的所有剩余类边际完全相同。两组对 \(T_3=R_3\cap\{(u,M)=1\}\) 的质量完全相同，且保留全部三标记负量 \(\asymp1\) 的尺度。对 \(f_-\) 而言，\(G\) 的全部正部连同换核误差是 \(o(1)\)；\(R_3\) 的归一核在轮内干净时为负，在其余点为零。因此 \(f_-\) 对**全部**正部的期望都是 \(o(1)\)，即使用其它正区和两支权求和也无法从这样的约束推出半额抵扣。对 \(f_+\)，\(R_2\) 在轮内干净时的正量已经以固定裕量超过整笔 \(T_3\) 的负量。两组可在 A/B 模型各自作同样构造。

将测度乘 \(X\) 后，总质量、真上筛所能约束的三标记质量、轮内边际和正测试的模型支配常数全都可以相同，同时抵扣结论相反。原窗的实际符号仍需用式 (5) 一类的真实联合估计来决定。

只看已选的两块正区时，可以把反例的改动进一步限制到全变差 \(\asymp1/\lambda\)。令 \(\mathfrak C\) 为轮内没有标记，\(R\) 为在轮外恰出现 \(f_2\) 或 \(f_4\) 的正形状，令 \(m=\mathbb P_*(R)\)。由于 \(R\) 中没有短标签，\(R\cap G=\varnothing\)。取模型密度
\[
 1-\mathbf1_{\mathfrak C}\mathbf1_R+\frac{m}{a}\mathbf1_{\mathfrak C}\mathbf1_G.
\]
它逐轮内配置保留积分，密度至多 \(1+O(\log(2z)/\lambda)\)，保留三标记质量并恰好清除两块正区。全变差等于 \(\mathbb P_*(\mathfrak C\cap R)\asymp1/\lambda\)。因此，在只用无权全变差比较来保证所选测试的符号时，\(O(1/\lambda)\) 级别且常数未足够小的误差仍不够；\(o(1/\lambda)\) 则由 \(m_*(P)\gg1/\lambda\) 给出模型符号向实际归一测度的转移。

相关分布定理的适用边界可对照 [Matomäki–Radziwiłł–Tao 的移位平均](https://arxiv.org/abs/1707.01315) 和 [Polymath 的有界间距与筛法奇偶障碍](https://arxiv.org/abs/1407.4897)。式 (4) 保留固定差六和原窗两个残基。此项仍只处理普通 \(u\) 为唯一主频的投影。
