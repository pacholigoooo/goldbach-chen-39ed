# 原右中心分段后的真实相关误差

固定 39ed 困难 B 行的原窗、真素 \(p=5w-2\)、右中心 \(v=n-p\) 与真实伴随 \(v+8=ts\)，以及原 \(B_{\pm,t}\) 的所有真素条件和权。设 \(L=\log X,\ J=1+\log L,\ Z=L^{40}\)，沿用原 \(D,Y\)。\(E\) 为 \(|E|=M\asymp X^{1-\eta}\) 个原目标，\(Z<t\le X^\kappa\) 为保留标签，\(\eta,\kappa>0\) 固定充分小。记 \(G(w)=\Lambda_2(w)/\log^2w\)。给一个预先固定的对数指数区间 \(I\)，以 \(V_{\pm,t}^{I}(n)\) 表示 \(V_{\pm,t}(n)\) 中右中心的**唯一最小**素因子 \(r\) 满足 \(\log_X r\in I\) 的部分，以 \(\mathcal Z_{\pm,t}^{I}(n)\) 表示同一右子库的双根参考。任何具体 \(n,t\) 的选择均可在取绝对值的误差之后进行。[原二次矩及 \(V_\pm\)](../Chen39QuadraticMobius.md) · [逐真实标签的谱估计](../Chen39CompanionFibers.md)

## 在原点上中心化

对右点 \(v=rm\)，令

$$
\alpha_v=\frac{\log r}{\log v},\qquad
d_v=\frac{\log D}{\log v},\qquad
\beta_v=\max(\alpha_v,1-\alpha_v-d_v),\qquad
\mathscr R(r,v)=\frac1{\alpha_v}
\left[\log\frac{1-\alpha_v-\beta_v}{\beta_v}\right]_+.
\tag{1}
$$

只在 \(Y<r\le D/Y,\ r\) 真素上使用此式。分子为正，因为 \(v>D^2\) 且 \(r\le D/Y\) 给 \(\alpha_v<1/2\)。裸真半素余因子相对于裸真素的密度由前稿计算。乘 \(\log v/\log r\) 后正好是 (1)。令 \(V_{-,t}^{I}[\mathscr R](n)\) 为在实际负点上再乘 \(\mathscr R(r,v)\) 的原权。定义

$$
\mathcal E_{I,t}(n)=V_{+,t}^{I}(n)-V_{-,t}^{I}[\mathscr R](n).
$$

则精确有

$$
V_{+,t}^{I}(n)-V_{-,t}^{I}(n)
=V_{-,t}^{I}[\mathscr R-1](n)+\mathcal E_{I,t}(n).
\tag{2}
$$

\(\mathcal E\) 是同一个 \(p,t,r\) 上的有号量。也可按原 Buchstab 等式，把 \(r\mid v\) 的余因子行写成
\(\log v[\mathbf1_{m\text{ 为允许的两异素积}}-\alpha_v\mathscr R(r,v)\mathbf1_{\mathbb P}(m)]\)
乘真 \(p\)、\(G(w)\mu^2(wv)\) 和原真实共同右掩码及 \(\log u\)。于是 (2) 的“中心化”仅用裸进程计算一个权函数。实际被减库存仍是真 \(B_{-,t}\)。

裸余因子换积分可在原窗的每个前缀及原模 \(5Wt\) 上执行。对固定正幂的 \(r\) 区间，逐 \(t\) 用 GRH，或通过对自由真素应用 BV 后合并 \(t\)。中心化后的裸主项相消。回到实际 \(\mathcal E\) 时，真 \(u,v+6,(v+8)/t\) 及真 \(p\) 仍都存在，并有 \(G(w)\)；裸误差界不提供这些掩码下的相消。[原物理前缀、真余因子和裸进程](Chen39FiberPairAndCenter.md#裸余因子确有主项以及实际五形限制的缺口)

充分大 \(X\) 上，\(\mathscr R(r,v)\ge2\) 一直做到 \(Y<r\) 且 \(\alpha_v\le1/4\)。此时 \(\beta_v=1-\alpha_v-d_v\)，两项都离零有固定距离。令 \(e_v=1/2-d_v=O_W(J/L)\)，则
\(\alpha_v\mathscr R=-\log(1-2\alpha_v)+O_W(e_v)\ge2\alpha_v+2\alpha_v^2-O_W(e_v)\)。原 \(r>Y\) 意味 \(\alpha_v\gg_W J^{-4}\)，所以 \(e_v=o(\alpha_v^2)\)。特别是固定 \(I_e\subset[0,c]\)、\(c<1/4\) 时该下界一致成立。若 \(r>v^{1/3}\)，真实正库为空且 \(\mathscr R=0\)，所以 \(\mathcal E=0\)，原差为 \(-V_-\)。整个原范围内 \(0\le\mathscr R\le4\log 2<3\)，因 \(d_v<1/2\) 且极限两段函数在 \(1/4\) 取最大值。第一段递增由 \(-\log(1-2x)/x\) 的正系数展开得出，第二段在正区上递减。

## 真 \(p,t\) 上晚段的二次相关误差

给好标签 \(t\nmid(n+8)(n+10)\) 定义

$$
\mathfrak U_t(n)=\frac{X\mathfrak S_{a,n}}{tL^4},
\qquad
A_-(I)=\frac1L
\sum_{\substack{Y<r\le D/Y,\ r\ {\rm prime}\\\log_X r\in I}}\frac{\log r}{r},
$$

并定义

$$
A_+(I)=
\sum_{\substack{Y<r\le V_1^{1/3},\ r\ {\rm prime}\\\log_X r\in I}}
\frac{\min(\log_Xr,(1-3\log_Xr)_+)+1/L}{r}.
$$

在原宏观交窗上 \(\mathfrak U_t(n)\asymp_W\Xi(n,t)\)。逐目标可直接用 \(\mathfrak U_t(n)\) 作上界单位，交窗较短时仍成立。对任意区间 \(I\) 和全部好 \(n,t\)，有无条件的真实估计

$$
\begin{aligned}
V_{\pm,t}^{I}(n)
&\ll_W A_\pm(I)\mathfrak U_t(n)+X^{.77},\\
V_{\pm,t}^{I,\le b}(n)
&\ll_W (b+1/L)A_\pm(I)\mathfrak U_t(n)+X^{.77},
\qquad 0<b\le1/20 .
\end{aligned}
\tag{3}
$$

第二行另外要求左 \(w\) 为真半素且其最小素因子 \(\rho\le X^b\)。两边都保留真 \(p,t\)、完整 \(G\mu^2(wv)\)、原中心次序和原物理窗。

证明在 \(v\) 方向使用原六根整数行。取行筛限 \(z_s=X^{1/100000}\)。左 \(w\) 为真素或最小素因子 \(>X^{1/20}\) 时，\(w\) 整体已通过 \(z_s\) 粗筛。否则固定实际最小素 \(\rho\le X^{1/20}\)，余因子真素且大于 \(z_s\)，并保留 \(G(w)\ll_W \log\rho/L\)。好标签上 \(\rho\ne t\)。\(\rho\mid k\) 的共同因子行因 \(\mu^2(wv)=0\) 已空，\(t\mid k\) 与 \(v\equiv-8\bmod t\) 不相容。负库固定 \(k=r\)，正库固定 \(k=r_1r_2\)。真 \(t\) 仍固定，筛 \((v+8)/t\)。原物理步长相应为 \(5Wtk\) 或 \(5Wtk\rho\)。除了有限固定步长素外，六根仍为 \(0,-2,-6,-8,n,n+2\) 的不同元素。恢复 \(\log u\log r\) 或 \(\log u\log v\) 的实际权，主费用分别给 \(A_-(I)\) 或 \(A_+(I)\) 的因子。

正库的关键带宽来自

$$
\max(r_1,V_0/(Dr_1))<r_2\le\sqrt{V_1/r_1}.
$$

略去开闭端点的一个格点不影响上界。若 \(\alpha=\log_Xr_1\)，两端是固定正幂，\(\log r_2\) 的宽不超过
\((L/2)\min(\alpha,(1-3\alpha)_+)+O_W(1)\)。按二倍窗用素倒数上界便得 \(A_+\) 的内层系数。左小因子另求 \(\sum_{\rho\le X^b}(\log\rho)/(L\rho)\ll b+1/L\)。每个 \(k\le O_W(X^{2/3})\) 唯一给出升序素对，故固定 \(t\) 的取整费用至多 \(X^{2/3+1/20+4128/100000+o(1)}\)，低于 (3) 的指数。可对全部 \(Z<t\le X^\kappa\) 再求和，取 \(\kappa<1/20\)。[真实整数行与标签次序](../Chen39QuadraticMobius.md#极不平衡两素的逐目标费用) · [六根有限进程上界](../../tools/ChenEightSieve39.lean#L278)

坏标签中，\(t\mid n+8\) 时真 \(p\asymp X>t\) 不可能。若 \(t\mid n+10\)，非零 \(V\) 必有 \(w=t\sigma\)，\(\sigma\) 真素，固定步长中只有一份 \(t\)，而 \(G(w)\ll\log t/L\)。其主量仍有 \(A_\pm(I)\) 的因子，并多乘 \(\log t/L\) 于同样的 \(\mathfrak U_t(n)\)。对全部坏 \(t>Z\) 求和，\(\sum_{t\mid n+10,t>Z}\log t/(tL)\ll 1/Z\)。即坏标签的实际 \(V\) 总费用为

$$
O_W\left(A_\pm(I)\frac{X\mathfrak S_{a,n}}{ZL^4}+X^{.77+\kappa}\right).
\tag{4}
$$

这也覆盖同 \(t=\rho\) 的那一列。该列的左 \(w\) 不是素数，在最终二次恒等式中 \(U=-(V_+-V_-)\) 逐点成立。

对固定 \(0<\delta\le1/60\)，取 \(I_\ell=[1/3-\delta,1/3+\delta]\)。素倒数部分求和给

$$
A_-(I_\ell)\ll\delta+1/L,\qquad
A_+(I_\ell)\ll_W(\delta+1/L)^2,\qquad
\mathscr R(r,v)\ll_W\delta+1/L .
$$

将其代入 (2)、(3)，得到真正 \(p,t\) 和全部右掩码上的晚段相关误差

$$
\begin{aligned}
|\mathcal E_{I_\ell,t}(n)|
&\ll_W(\delta+1/L)^2\mathfrak U_t(n)+X^{.77},\\
(V_+-V_-)_{I_\ell,t}(n)
&=-V_{-,t}^{I_\ell}(n)
+O_W\big((\delta+1/L)^2\mathfrak U_t(n)+X^{.77}\big).
\end{aligned}
\tag{5}
$$

这是晚段的实际线性负账及二次相关误差。更晚的 \(r>V_1^{1/3}\) 直接是纯负账。对一般早段，(3) 仍把与小左半素的重叠压为 \(O_W((b+1/L)(|I|+1/L)\mathfrak U_t(n))\)，但完整早段相关误差并未取得第二个带宽因子。队长 (2b) 也可原样用于固定右区间，给这小左部分以同一实际 \(\mathcal Z_{\pm,t}^{I}\) 计价的 \(100b/7\) 上盖。[原左短因子逐伴随上界](../Chen39QuadraticMobius.md#对同一个实际伴随给出显式上系数)

## 可直接用于每个右区间的 5.389 上盖

下面把真实 \(V_{-,t}^I\) 按它自己的右双根库存计价。取 \(\theta=.499,\ b_* = .147,\ s_*=\theta/b_*\in(3,4)\)。先证在原真谱输入下，对每个预先固定的右区间 \(I\)，

$$
V_{\pm,t}^{I}(n)\le 5.389\,\mathcal Z_{\pm,t}^{I}(n)+e_{\pm,t,I}(n),
\qquad
\sum_{n\in E,t,\pm}e_{\pm,t,I}(n)=o(MX/L^4).
\tag{6}
$$

这里模型只筛真 \(p\) 的左列，右权保持实际。先付左最小素因子 \(\rho\le Z\) 的半素部分，由队长 (2a) 的同一证明和 \(\log Z/L=o(1)\) 给全部标签绝对误差 \(o(MX/L^4)\)。对 \(Z<\rho<X^{b_*}\) 的真实半素，记 \(x=\log_X\rho\)，取余筛级 \(X^{\theta-x}\)、截止 \(X^{(\theta-x)/2}\) 的普通非负 Rosser 上权，从余筛素中去掉 \(\rho\)。真余因子 \(\sigma\asymp X/\rho\) 通过全部筛素。在这个区间 \(G(w)\le(1+O_W(L^{-1}))2x(1-x)\)。

合并 \(\rho\) 与余筛后，同一个展开除数可有多个标记，但系数绝对值至多
\(\sum_{\rho\mid d}2x(1-x)\le2\log_X d\le2\theta<1\)。模数也能真实分裂。记余 Rosser 质因子指数递减，前缀和为 \(S_i\)。上权连同第一项均有 \(S_i+\alpha_i\le\theta-x\)，因为第一枚受立方条件。把 \(x\) 插入有序列。插入后的旧项至多多 \(x\)。若插入位置非首项，其前一旧指数 \(\alpha_j\ge x\)，故新项的前缀加当前指数为 \(S_j+2x\le S_j+\alpha_j+x\le\theta\)。首项不需此条件，最大指数至多 \(\max(b_*,\theta/3)<1/3\)。小块 \(X^{o(1)}\) 按原法并入第一模。于是原逐 \(n,t\) 的两根转移适用这份真实联合权。主要区别是此处级别随实际 \(\rho\) 变化，插入条件保证所有标记共同使用原小弧。[原相邻条件及真实模分裂](../Chen39RosserLeast.md#普通-rosser-权的实际除数) · [原低素块处理](../Chen39CompanionFibers.md)

深度 2 的余上筛在同一 \(\mathcal Z_B\) 单位给 \(2/(\theta-x)\)。从 Euler 积删掉 \(\rho\) 只改 \(1+O(1/Z)\) 因子。求和实标记得低部上系数

$$
4\int_0^{b_*}\frac{1-x}{\theta-x}\,dx
=4\left[b_*+(1-\theta)\log\frac{\theta}{\theta-b_*}\right].
\tag{7}
$$

其余高部在 \(S_{b_*}(w)=\mathbf1_{P^-(w)\ge X^{b_*}}\) 上。对其中的真复合 \(w\)，\(G(w)\mu^2(wv)\le1/2\)。将 \(X^{b_*}\le\rho\le X^{\theta-2b_*}\) 的标记权 \(x\) 相加，至多 \(1+O_W(1/L)\)，有标记即确知 \(w\) 合数。故可从 \(P_0S_{b_*}\) 的上界扣去该真实标记总权的一半，乘 \(1+O_W(1/L)\) 的安全因子。标记后的下权取筛限 \(X^{b_*}\)、余级 \(X^{\theta-x}\)，深度至少 2。标记是唯一最大因子，余下第一项即使未受检也有 \(x+2\alpha_1\le x+2b_*\le\theta\)，之后用普通相邻条件。把这份新的下权也对同一 \(B_{\pm,t}^{I}\) 作原谱转移。可扣系数为

$$
\frac{e^{-\gamma_{\rm E}}}{2b_*}\int_{b_*}^{\theta-2b_*}
f((\theta-x)/b_*)\,dx
=\int_0^{s_*-3}\frac{\log(1+u)}{2+u}\,du .
$$

\(S_{b_*}\) 的原上系数是 \((2/\theta)(1+\int_0^{s_*-3}\log(1+u)/(2+u)\,du)\)。与 (7) 及实物抵扣合计，得到

$$
\frac2\theta
+4\left[b_*+(1-\theta)\log\frac{\theta}{\theta-b_*}\right]
+\left(\frac2\theta-1\right)\int_0^{s_*-3}\frac{\log(1+u)}{2+u}\,du
<5.389 .
\tag{8}
$$

严格间隔吸收统一的 \(o(1)\) 模型误差。下文有理程序给严格上界，被积函数在 \(0\le u\le s_*-3<1\) 递增，因 \(1+1/(1+u)>\log(1+u)\)。原谱误差仍可逐 \(n,t\) 在任意固定有限区间上合并。此处用了项目 Dirichlet GRH 处理真 \(p\)，两模小弧用 Shao–Teräväinen 的命题 6.6。没有添加右端素性相关假设。[原线性筛函数](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/weighted-sieves-with-switching/986429394BA969687D48224E177E2F1C) · [两模小弧的原始命题](https://arxiv.org/pdf/2006.05954#page=29)

## 可实际检验的单侧比较

在任意所选好对 \(\mathcal U\subseteq\{(n,t)\}\) 上加总。对固定 \(I_e\subset[0,c]\)、\(c<1/4\) 和晚段 \(I_\ell\)，早段的真实主权至少为 \(V_{-,I_e}(\mathcal U)\)，晚段的实际负费至多 \(V_{-,I_\ell}(\mathcal U)\)。用 (3)、(6) 可把后者逐 \(n,t\) 按自身实际负库参考或区间长度上盖付费。故足够的单侧输入是

$$
\mathcal E_{I_e}(\mathcal U)
\ge -V_{-,I_e}(\mathcal U)
+V_{-,I_\ell}(\mathcal U)
+\epsilon_0\sum_{(n,t)\in\mathcal U}\mathfrak U_t(n).
\tag{9}
$$

这正给所选两段的实际正余量。晚段已由 (5) 实付，其相关误差一阶内不能充当无条件的早段退款。也可以用完全实测的右参考构造一个充分条件。将已有下界 \(.14655\,\mathcal Z_{+,t}^{I_e}\) 用在同一早区，和 (6) 相减，得到

$$
\sum_{\mathcal U}(V_+-V_-)_{I_e\cup I_\ell}
\ \ge\
.14655\,\mathcal Z_{+}^{I_e}(\mathcal U)
-5.389\,\mathcal Z_-^{I_e\cup I_\ell}(\mathcal U)
-o(MX/L^4).
\tag{10}
$$

因此若实际正参考至少是实际负参考的 37 倍，(10) 的净系数大于 \(0.00087\) 乘两参考之和。若该和达到 \(MX/L^4\) 量级，谱余项不影响这个正余量。这个实库条件和 (9) 目前都待证。裸比大于 2 不含这些实库或真实掩码的估计。仅有右真实 \(u,v+6\) 已要求同一个 \(u,5u+4\) 同时为素。若任一原右区间的实际 \(V_+-V_-\) 已有 \(cMX/L^4\) 正量，则至少有 \(\gg X/L^6\) 个不同的实际正中心。因为每个右点只属于一个真实 \(t\)，至多配 \(M\) 个原目标，而每点 \(G\le1\)、原对数权为 \(O_W(L^2)\)。因此这份正量确会给一批新的真实 \(u,5u+4\) 见证。

解析证明是纸面推导。已复算 24,494 组允许的标记插入，其中 9,383 组标记不是最前项。有理程序所得上界在 \(5.38779008\) 与 \(5.38779009\) 之间。

### 有理数复算

~~~python
from fractions import Fraction as F

def log_up(x):
    t = (x-1)/(x+1)
    return 2*sum(t**(2*j+1)/(2*j+1) for j in range(16)) + 2*t**33/(33*(1-t*t))

def ceiling(x):
    return -(-x.numerator//x.denominator)

theta,b = F(499,1000),F(147,1000)
k,scale = 1024,10**12
h = (theta/b-3)/k
integral = h*F(sum(ceiling(scale*log_up(1+i*h)/(2+i*h))
                   for i in range(1,k+1)),scale)
v_up = 2/theta + 4*(b+(1-theta)*log_up(theta/(theta-b))) + (2/theta-1)*integral
assert v_up < F(5389,1000)
assert 37*F(14655,100000)-F(5389,1000) == F(667,20000)
~~~
