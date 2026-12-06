# 预选右素数子库与左真素的带符号转移

## 官仓及公开定理的可用范围

官仓的 `PrimeLocalCompatibleColors` 可直接转移普通左素性。固定目标行 \(n\equiv b\bmod W\) 和右行 \(q\equiv b_0\bmod W\)，假设 \((b-b_0,W)=(b_0,W)=1\)。令左集为全体素数。若同一无限预选右素数集在右行每个固定约化细类中有统一正的相对下密度，则对细目标 \(r\bmod d\)、\(2W\mid d\)，可在右类续选一个避开 \(0,r\) 的单位类，左类密度为 1。该定理于是给原目标行 \(o(X)\) 异常。它并不指定物理右窗或给固定幂次例外。真双中心库在每个固定约化类中相对下密度为零，因为二根上筛给 \(O(X/(\log X)^2)\) 个 \(q,q+6\) 都素的右点。[官仓证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7bb2ab78d89d7045fd131972decaf9cc7fd10ad6/lean/Conjectures/Goldbach/PrimeLocalCompatibleColors.lean#L7394)


## 幂次稀薄右库的 Ramanujan 有号条件

令 \(I\subset[cX,CX]\) 为原物理左窗，\(P_I(t)=\mathbf1_I(t)\mathbf1_{\mathbb P}(t)\log t\)。预先固定任意 \(0\le F(q)\le1\)，支撑在长度 \(O(X)\) 的右窗。记 \(M=\sum_q F(q)\ge X^\mu\)，其中 \(\mu>1/2\) 固定。定义
\[
  D_R(t)=\sum_{r\le R}\frac{\mu(r)}{\varphi(r)}c_r(t),\qquad
  B_R(n)=\sum_q F(q)\mathbf1_I(n-q)D_R(n-q).
\]
在 Dirichlet GRH 下，固定 \(0<\rho\le3/8\)，取 \(R=X^\rho\)。若 \(2\rho+\mu>1\)，则对任意固定 \(A>0\) 及任意
\[
  0<\delta<\min(\mu-1/2,\;2\rho+\mu-1)
\]
有
\[
 |(P_I*F)(n)-B_R(n)|\le M/(\log X)^A
\]
在除 \(O(X^{1-\delta})\) 个目标以外成立。例外集依赖于同一预置 \(F\)。特别是 \(B_R(n)\ge2M/(\log X)^A\) 给实际同点普通左素权下界，真左素数量至少 \(\gg M/(\log X)^{A+1}\)。若 \(F\) 已保留两中心和两伴随真条件，它们都原样传递。若左式还要求 \(p+2\in P_2\) 或 \((p+2)/5\) 真素，需要另一项输入。

核心 Fourier 界为
\[
 \|\widehat{P_I-\mathbf1_I D_R}\|_{\infty}
    \ll (X^{3/4}+X/R)(\log X)^C .
\]
写 \(\alpha=a/q+\beta\)，取 Dirichlet 近似 \(q\le\lfloor\sqrt X\rfloor\)、\(|\beta|\le1/(q(\lfloor\sqrt X\rfloor+1))\)。Friedlander–Goldston 式 (1.15) 给真素和在该点的误差
\(\ll \sqrt{qX}(\log X)(\log X+\sqrt{|\beta|X})\)，故为 \(O(X^{3/4}(\log X)^C)\)，对原区间两端分别应用即可。主项是 \(\mu(q)/\varphi(q)\) 乘实际区间的 \(\sum_{t\in I}e(\beta t)\)。在 Ramanujan 模型中，若 \(q\le R\) 则 \(a/q\) 是唯一直接匹配项，系数和相位与这个主项完全相同，含 \(\mu(q)=0\) 的零项。

对每个不同于 \(a/q\) 的既约分数 \(b/r\)、\(r\le R\)，在圆周上有
\[
 \|\alpha-b/r\|\ \ge\frac{1}{qr}-|\beta|
 \ \ge\frac{1-R/\sqrt X}{qr}\ \ge\frac{1}{2qr}.
\]
因此即使 Dirichlet 近似不是模型分数中最近的点，最近的不匹配项乘系数后仍至多 \(O(qr/\varphi(r))=O(\sqrt X(1+\log\log X))\)。除去这个最近项，模型分数两两相隔至少 \(1/R^2\)。从 \(\alpha\) 按距离排列时，第 \(j\ge2\) 个距离至少 \((j-1)/(2R^2)\)，故其几何和绝对值总计 \(O(R^2\log X)\)。这一分离同时覆盖 \(|\beta|\) 接近 \(1/(q\sqrt X)\)、跨整数端点以及 \(q>R\) 时存在另一更近模型分数的情形。若 \(q>R\)，真素主项本身为 \(O(X(1+\log\log X)/R)\)。最后 Parseval 的误差二次和至多 \(M\|\widehat{P_I-\mathbf1_I D_R}\|_\infty^2\)，取阈值 \(M/(\log X)^A\) 即得上述例外数。[Friedlander–Goldston 原稿式 (1.15)](https://www.researchgate.net/publication/228542795_Sums_of_Three_or_More_Primes)

## 可保留真实右禁根的二次输入

若全体所论的 \(n-q\) 都在 \(I\)，可用如下有限二次条件支付 \(B_R(n)\)。对每枚轮外素数 \(\ell\)，选由一组固定整数平移给出的真实允许类 \(S_\ell\)，例如把 \(0,-2,-6,-8\) 的四个根全部去掉，但这需要所取的自由伴随确实粗到相关尺度。固定轮内取实际右类。令 \(m_r(a)\) 为该 CRT 分布对 \(e(-aq/r)\) 的期望。只需
\[
 \sum_{r\le R}\frac{\mu(r)^2}{\varphi(r)^2}
          \sum_{(a,r)=1}|\widehat F(a/r)-M m_r(a)|^2
          \ll M^2X^{-\varepsilon}.
\]
由既约频率的对偶大筛，真实 \(B_R\) 与 CRT 主量的目标平方和至多此式右边乘 \(O(X+R^2)\)。局部主因子为
\[
 \frac{\ell}{\ell-1}\left(1-\frac{\mathbf1_{n\bmod\ell\in S_\ell}}{|S_\ell|}\right).
\]
可行低轮上的因子为正，轮外只有 \(O(1/\ell^2)\) 的负偏差。固定禁根平移组成 \(g(n)\)，令 \(g(n)\) 为相应 \(n+j\) 的积。模型第 \(r\) 项的绝对值不超过 \(C^{\omega(r)}(r,g(n))/r^2\)，故超出 \(R\) 的尾为 \(O(X^{o(1)}R^{-1+o(1)})\)。证明时展开 \((r,g(n))=\sum_{d\mid(r,g(n))}\varphi(d)\)，再分别求 \(d\le R\) 和 \(d>R\) 的倍数。实际右库不足以保证这条二次输入，普通全单位类模型也会漏掉真双中心的固定禁根。

## 真实单轴上的逐短窗有号主项

令 \(H=X^\theta\)，固定 \(\theta>3/5\)，\(0<\rho<\theta-1/2\)，以及 \(R=X^\rho\)。Perelli–Pintz–Salerno 的短区间均值给原真素 \(q\) 上的这一条无条件短窗结论。均匀于 \(Y\in[X,2X]\)，
\[
 \sum_{Y<q\le Y+H}\mathbf1_{\mathbb P}(q)\log q\;D_R(q+6)
    =H\mathfrak S(6)+o(H),\qquad \mathfrak S(6)>0 .
\]
展开 \(c_r(q+6)=\sum_{d\mid(r,q+6)}d\mu(r/d)\)。固定 \(d\) 的绝对系数和至多
\((d/\varphi(d))\sum_{s\le R/d}1/\varphi(s)\ll(\log X)^C\)，因此短均值可同时支付全部误差。非单位根只会命中远离原窗的有限素点。约化类主项按 CRT 恰为截断素对奇异级数，尾由上面的除数论证处理。任何可容许的固定仿射 \(Aq+b\) 可同算，例如在真实素数 \(u\) 上测试 \(5u-2\)。剩余算术命题是同一原真素权上 \(\mathbf1_{\mathbb P}(q+6)\log(q+6)-D_R(q+6)\) 的单侧带符号估计，并保留所需真实伴随。[短区间 Bombieri 定理原文](https://www.numdam.org/item/ASNSP_1984_4_11_4_529_0.pdf#page=3)

## 单轴正量可被第二轴余项完全抵消

令 \(B\) 为同一个真实的零一素数子库，在所有差六边及 \(u,5u-2\) 边上至多保留一端。由森林配色，在上述短窗及其全部子窗内，\(\mathbf1_B-\tfrac12\mathbf1_{\mathbb P}\) 的任意 Fourier 系数为 \(O(\sqrt H)\)。若 \(\theta_B(q)=\mathbf1_B(q)\log q\)，分部求和并使用 \(D_R\) 的 Fourier 系数绝对和至多 \(R\)，可知
\[
 \sum_{q\in I}\theta_B(q)D_R(q+6)
   =\tfrac12H\mathfrak S(6)+o(H)
 \quad \bigl(R\sqrt H\log X=o(H)\bigr).
\]
但 \(\theta_B(q)\theta_B(q+6)=0\) 逐点成立，故第二轴替换余项恰为
\[
 \sum_{q\in I}\theta_B(q)\left(\theta_B(q+6)-\tfrac12 D_R(q+6)\right)
   =-\tfrac14H\mathfrak S(6)+o(H).
\]
以 \(5u-2\) 作第二轴有同样的结论。预先固定的有界掩码可并入同一个一阶配色比较，误差乘其无穷范数，掩码本身的单轴主项仍要单独证明。这给出了真实素数支撑子库上主项被完全抵消的例子。
