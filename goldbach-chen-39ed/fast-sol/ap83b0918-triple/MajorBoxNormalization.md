# 39ed 共享素数的二维主盒

## 同点积分与主盒区域

取实际共同右窗对应的整数区间
\[
 I=(L,U],\qquad
 L=\left\lfloor\frac{\lfloor5X/6\rfloor+8}{5}\right\rfloor,\qquad
 U=\left\lfloor\frac{\lfloor7X/8\rfloor+2}{5}\right\rfloor,\qquad
 H=U-L=X/120+O(1).
\]
令 \(e(t)=e^{2\pi it}\)、\(w(v)=\mathbf1_{v\text{ 素}}\log v\)。
A 支取 \((c,d)=(-8,-2)\)，B 支取 \((-2,4)\)。定义
\(f_0(v)=v,\ f_1(v)=5v+c,\ f_2(v)=5v+d\)，以及
\[
 F_i(\theta)=\sum_{u\in I\cap\mathbb Z}w(f_i(u))e(u\theta),\qquad
 T_{c,d}(X)=\sum_{u\in I\cap\mathbb Z}\prod_{i=0}^2w(f_i(u)).
\]
在单位 Haar 质量的 \(\mathbb T^2\) 上，置
\((\theta_0,\theta_1,\theta_2)=(t,s,-t-s)\)。正交性分别给 \(u_0=u_2\)
和 \(u_1=u_2\)，所以
\[
 T_{c,d}(X)=\int_{\mathbb T^2}F_0(t)F_1(s)F_2(-t-s)\,dt\,ds.
\]
长度因子始终取物理 \(u\) 窗的 \(H\)。
[原窗与前缀下标](../ap83b0918/README.md#L59)

取整数 \(Q\asymp(\log X)^{12}\)（可直接用旧一维证书的分母上界），
\(W=Q/(L-2)\)，于是 \(HW\asymp Q\)。令 \(\mathcal M\) 为圆周上所有
约分中心 \(\gamma=a/q\)（\(q\le Q\)）的半宽 \(W\) 弧并。旧弧彼此不交，
因 \(2WQ^2<1\) 对充分大的 \(X\) 成立。
若三频都在 \(\mathcal M\)，唯一写成 \(\theta_i=\gamma_i+\beta_i\bmod1\)，
\(|\beta_i|\le W\)。于是
\(\|\sum_i\gamma_i\|_{\mathbb T}\le3W\)，且非零时该距离至少
\(1/\operatorname{lcm}(q_0,q_1,q_2)\ge Q^{-3}\)。
由于 \(3WQ^3<1\)，必有 \(\sum_i\gamma_i=0\) 于 \(\mathbb T\)，
再用 \(3W<1\) 得 \(\sum_i\beta_i=0\) 于 \(\mathbb R\)。

因此三频主区是互不相交的平移六边形之并，忽略零测边界。
每个中心为 \((\gamma_0,\gamma_1)\)，要求包括第三频在内的三个约分分母均 \(\le Q\)。
每个相对区域是
\[
 K_W=\{(x,y)\in\mathbb R^2:\ |x|\le W,\ |y|\le W,\ |x+y|\le W\}
\]
且面积 \(3W^2\)。共有 \(O(Q^4)\) 个中心，总面积 \(O(Q^6/X^2)\)。
圆周上的 \(0/1\) 弧按周期性视为同一个弧。

可用共同分母 \(D=\operatorname{lcm}(q_0,q_1,q_2)\) 给二维中心编号。
取 \((a,b)\bmod D\) 满足 \((a,b,D)=1\)，三中心为 \(a/D,b/D,-(a+b)/D\)。
截断对应于
\[
 \frac D{(a,D)},\quad\frac D{(b,D)},\quad\frac D{(a+b,D)}\ \le Q.
\]
三个分母的每个素数最高幂至少出现两次，所以 \(D^2\mid q_0q_1q_2\)。
共同分母可以大于 \(Q\)。例如 \(5/6,9/14,11/21\) 和为 2，
三个分母都至多 21，而 \(D=42\)，且这三项的 Fourier 系数均非零。

## 实际素数谱展开与实积分

置 \(V(\beta)=\int_L^U e(\beta x)\,dx\)。对约分 \(a/q\) 及 \(i=0,1,2\)，
定义
\[
 B_0(q,a)=\frac1{\varphi(q)}\sum_{\substack{r\bmod q\\(r,q)=1}}e(ar/q)
          =\frac{\mu(q)}{\varphi(q)},\qquad
 B_i(q,a)=\frac5{\varphi(5q)}
       \sum_{\substack{r\bmod q\\(5r+c_i,5q)=1}}e(ar/q)\quad(i=1,2),
\]
其中 \(c_1=c,c_2=d\)。对 \(u\bmod q\) 分行，分别对模 \(q\) 或 \(5q\)
应用单素进程误差，最后对 \(e(\beta u)\) 做分部求和。
用官仓 GRH 进程误差时，互素行在 \(u\) 前缀上的误差为
\(O(\sqrt X(\log X)^2)\)，统一于所有 \(L\le u\le U\) 和 \(q\le Q^2\)。
将 \(\Lambda\) 换成 \(w\) 的素幂误差在每条行上也被这个量覆盖。
非互素行中的真素只能整除固定模数，合计权 \(O(\log(5q))\)。
进程误差系数统一后有
\[
 F_i(a/q+\beta)=B_i(q,a)V(\beta)
     +O\!\left(q\sqrt X(\log X)^2(1+H|\beta|)+\log(5q)\right).
\]
这里的 5 只来自模 \(5q\) 的素数变量随 \(u\) 的斜率。
\(\lvert B_0\rvert\le1,\ \lvert B_i\rvert\le5/4\)，因为后者的单位类
都在模 5 的一个固定单位类中。由 Chebyshev，实际谱也统一为 \(O(X)\)。
三项乘积作逐项替换，取 \(q\le Q,\ |\beta|\le W\)，得三频主区总展开误差
\[
 O(X^2\sqrt X\,Q^2(\log X)^2\cdot Q^6/X^2)
 =O(\sqrt X\,Q^8(\log X)^2).
\]
同一纸面主区渐近也可只用经典 Siegel–Walfisz。在模数范围
\(5Q^2\ll(\log X)^{24}\)，任意固定 \(B\) 的行误差 \(O_B(X/(\log X)^B)\)
代替上式的 \(\sqrt X(\log X)^2\)。普通素数总权用模 2 的结果加素数 2。
因此原三频主区和后文扩展区的积分展开误差都可做到
\(O_A(X/(\log X)^A)\)，其中 \(A\) 任意固定且用相应更大的 \(B\)。
[官仓 GRH 进程定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3897) ·
[Thorner–Zaman 第 1.2 节的一元 Siegel–Walfisz](https://arxiv.org/pdf/2108.10878#page=3)

每个六边形的实因子为
\[
 J_W=\int_{K_W} V(x)V(y)V(-x-y)\,dx\,dy
     =H+O\!\left(\frac{\log(2+HW)}{W}\right).
\]
为证绝对可积性，令 \(g(z)=\min(1,1/|z|)\)。有
\((g*g)(z)\ll\log(2+|z|)/(1+|z|)\)。
当 \(|z|\ge2\)，在 \(|t|\le|z|/2\) 和 \(|z-t|\le|z|/2\) 分别积一项的
对数尾，其余分为 \(|t|\le2|z|\) 和外侧，贡献 \(O(1/|z|)\)。
当 \(|z|<2\)，用 \(g\in L^2\) 和 Cauchy–Schwarz。
于是缩放 \(x,y\) 以 \(H\) 为单位后，越出任一边
\(|Hx|,|Hy|,|H(x+y)|>HW\) 的绝对积分至多
\(O(H\log(2+HW)/(HW))\)，三者由行列式绝对值为 1 的换元互换。
在整平面上用 Plancherel，
\(\int_{\mathbb R}V(y)V(z-y)\,dy=V(z)\)，这是 \(1_{(L,U]}^2=1_{(L,U]}\) 的 Fourier 形式。
再积 \(\int |V(z)|^2dz=H\)。

## 先聚合同分母分子，再作绝对收敛

令 \(C_Q\) 为 \(\sum_i\gamma_i=0,\ q_i\le Q\) 的中心系数
\(\prod_i B_i(q_i,a_i)\) 之和。每项 \(B_i\) 遇到非平方自由 \(q_i\) 时为零。
这是因为允许剩余类仅看 \(q_i\) 的根基，原始加法特征沿其提升陪集求和为零。
当 \(i=1,2\) 且 \(5\mid q_i\)，在 5 坐标所有剩余类均允许，同样为零。
中心关系随后排除非零贡献的 \(5\mid q_0\)。
所以只需平方自由且与 5 互素的分母三元组，并从两个斜率 5 的因子提出 \((5/4)^2\)。

对素数 \(\ell\ne5\)，令 \(r_i\bmod\ell\) 是 \(f_i\) 的唯一根。
局部 Fourier 系数对应归一函数
\(h_i(r)=\mathbf1_{r\ne r_i}/(1-1/\ell)\)，从而
\[
 b_i(t)=\ell^{-1}\!\sum_{r\bmod\ell}h_i(r)e(tr/\ell),\qquad
 b_i(0)=1,\qquad b_i(t)=-\frac{e(tr_i/\ell)}{\ell-1}\ (t\ne0).
\]
CRT 表示平方自由中心 \(\gamma_i=\sum_{\ell\mid q_i}t_{i,\ell}/\ell\bmod1\)。
在每个素数坐标，中心关系为 \(\sum_i t_i=0\bmod\ell\)。
给定分母三元组，即给定每个 \(\ell\) 的非零支撑集合 \(S_\ell\)，
可取空集、任一二元集或全集。按分母分组需先对每个固定支撑作有限和
\[
 A_\ell(S)=\sum_{\substack{\sum_i t_i=0\bmod\ell\\\{i:t_i\ne0\}=S}}
                  \prod_i b_i(t_i).
\]
分组后的权为 \((25/16)\prod_{\ell\mid D} A_\ell(S_\ell)\)。
对好素数 \(\ell\ge7\)，三根互异，故
\[
 A_\ell(\{i,j\})=-\frac1{(\ell-1)^2},\qquad
 A_\ell(\{0,1,2\})=-\frac2{(\ell-1)^3}.
\]
第二式从二维完全特征和删去 \(t_0=0,t_1=0,t_0+t_1=0\) 三条线得出。
好素数上整平面和与每线上的和均为零，容斥留下 \(+2\)，
再乘三个非零 Fourier 系数的负号。
若先对单个分子中心取绝对值，仅单素数支撑就每 \(\ell\) 贡献
\[
 \frac3{\ell-1}+\frac{\ell-2}{(\ell-1)^2}\asymp\frac1\ell ,
\]
该和发散。分母截断保持组内分子的完整性。

对任意 \(0<\delta<1\)，把分组绝对权再乘 \(D^\delta\) 后仍可求和。
其 Euler 乘积好素数因子是 \(1+O(\ell^{-2+\delta})\)，2、3 只给有限因子。
若某 \(q_i>Q\)，则 \(D>Q\)。于是截断误差
\(C_Q-\sigma=O_\delta(Q^{-\delta})\)。每个素数对所有支撑之和等于
\[
 \frac1\ell\sum_{r\bmod\ell}\prod_i h_i(r)
 =\frac{1-\nu_\ell/\ell}{(1-1/\ell)^3},\qquad
\]
等式来自反演后对同一个 \(r\) 求平均。对 5，直接使用三式的归一允许函数也给
上面提出的 \(25/16\)。

| \(\ell\) | A 支根 | B 支根 | 局部乘子 |
| --- | --- | --- | --- |
| 2 | \(0\) | \(0\) | \(4\) |
| 3 | \(0,1\) | \(0,1\) | \(9/8\) |
| 5 | \(0\) | \(0\) | \(25/16\) |
| 7 | \(0,3,6\) | \(0,2,6\) | \(49/54\) |
| \(\ell\ge7\) | 三个互异根 | 三个互异根 | \((1-3/\ell)/(1-1/\ell)^3\) |

三根发生碰撞的素数只能整除 \(cd(c-d)\)，在两支均仅涉及 2、3，5 已单独处理。
故两支共享正的归一常数
\[
 \sigma=\frac{225}{32}\prod_{\ell\ge7,\ \ell\ {\rm prime}}
              \frac{1-3/\ell}{(1-1/\ell)^3}.
\]
用 \(\delta=1/2\)，三频都在原主弧的实际积分为
\[
 \sigma H+
 O\!\left(\sqrt X Q^8(\log X)^2+XQ^{-1/2}
                    +X\frac{\log(2+Q)}{Q}\right)=\sigma H+o(X).
\]

固定 \(u\equiv b\bmod M\) 时可用 \(u=b+Mv\) 重新推同一个二维积分。
若 \(b\) 避开所有 \(\ell\mid M\) 的根，新的实长度为 \(H/M+O(1)\)，
局部乘子相对原式放大 \(\prod_{\ell\mid M}(1-\nu_\ell/\ell)^{-1}\)。
若 \(b\) 命中任一这样的根，相应素数在原窗内充分大时没有贡献。
特别对 \(M=210\)，可容类每支恰有
\((2-1)(3-2)(5-1)(7-3)=16\) 个，每类主盒质量为 \(\sigma H/16+o(X)\)。
此处的主盒在参数 \(v\) 的频率上定义，\(M\) 是固定常数。

## 恰两频原主弧的补区也可支付

假设三频中恰有两频在 \(\mathcal M\)。由这两频唯一中心推出第三中心为其负和，
约分分母至多 \(Q^2\)，偏移至多 \(2W\)。对充分大 \(X\)，
\(4WQ^4<1\)，故三个扩展主弧的中心还是逐坐标唯一。
固定中心三元组后，原主弧条件精确是 \(q_i\le Q\) 且 \(|\beta_i|\le W\)。
恰两频在原主弧的相对区域因此只依赖分母截断情况，不依赖三个分子。
每对频率坐标之间的换元是环面自同构，故这整个区域面积
至多 \(3\,\operatorname{meas}(\mathcal M)^2=O(Q^6/X^2)\)。

用较宽的 \(|\beta|\le2W,\ q\le Q^2\) 展开，单谱误差
\(O(\sqrt XQ^3(\log X)^2)\)，积分误差 \(O(\sqrt X Q^9(\log X)^2)\)。
若有某 \(q_i>Q\)，对应实积分的绝对值 \(\ll H\)，按完整分母三元组聚合后
用 \(O(Q^{-1/2})\) 的系数尾。若三 \(q_i\le Q\)，则该相对区域在六边形外，
实积分绝对值 \(O(\log(2+HW)/W)\)，再用分组绝对收敛。
因此恰两频在原主弧的补区总有符号贡献为
\[
 O\!\left(\sqrt X Q^9(\log X)^2+XQ^{-1/2}
                    +X\frac{\log(2+Q)}{Q}\right)=o(X).
\]

剩余待控的是三频中至少两频落在原小弧时的同点有符号积分 \(R_{c,d}(X)\)。
上述结果给 \(T_{c,d}(X)=\sigma H+\operatorname{Re}R_{c,d}(X)+o(X)\)。
例如逐尺度下界 \(\operatorname{Re}R_{c,d}(X)\ge-\sigma H+\epsilon X\)
对某固定 \(\epsilon>0\) 足以给 \(\gg X/(\log X)^3\) 个真三素共同 \(u\)。
这一缺项尚未加入左陈条件或其它随 \(n\) 变化的掩码。
