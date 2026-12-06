# 原始 Hurwitz 系数的低素模平均与共同频率

记 \(A(m)=3H(3m^2)\)，\(x(m)=(A(m)-m)/2-1\)。在 \(m\equiv5\bmod6\) 上，\(x(m)\) 是非负整数，恰在素数取零。\(q,t=q+6\) 总属于这个余类，中央窗三变量 \(p=n-q,q,t\asymp X\)。写 \(L=\log X,\ J=1+\log L\)。以下各实际权可保留真陈左端和两条真 \(P_2\) 伴随。[导子局部公式和素点判别](HeckeSquareGate.md) · [完整伴随的单模整除](WholeCompanionHeckePhase.md)

## 对多对数小素模的有向下界

设 \(T=x(q)+x(t)\)，所以 \(T=0\) 当且仅当两中心皆素。对任意中心有 \(A(m)\ll XJ^2\)。从局部乘积看，每个 \(r\mid m\) 至多带来 \(1+2/(r-1)\) 的归一乘因子。在 \(r\le L\) 用全部素数的 Mertens 积，在 \(r>L\) 用 \(\#\{r\mid m:r>L\}\le O(L/\log L)\)，所得即为此界。取足够大的绝对常数 \(C\) 使 \(T\le CXJ^2\)。对 \(Y<\ell\le2Y\) 的素数，令
\[
 Z_Y(T)=\frac{\sum_{\ell\mid T,\ Y<\ell\le2Y}\log\ell}
                   {\vartheta(2Y)-\vartheta(Y)},\qquad
 \beta=\frac{\log(CXJ^2)}{\vartheta(2Y)-\vartheta(Y)}.
\]
有 \(Z_Y(0)=1\)，正整数 \(T\) 上则 \(0\le Z_Y(T)\le\beta\)。若 \(\beta<1\)，每个同点权 \(0\le w_q\le1\)、质量 \(M=\sum w_q\) 均满足
\[
 0\le R(w)-\sum_q w_q\frac{Z_Y(T)-\beta}{1-\beta}
       \le \frac{\beta M}{1-\beta}.                                          \tag{1}
\]
每个 \({\bf1}_{\ell\mid T}\) 又是模 \(\ell\) 的一个完整加性特征和。对固定 \(\xi\) 的中央原真伴随库 \(F_n(\xi)\)，有 \(M\ll_\xi\mathcal Y_n\)，\(\mathcal Y_n=X\mathcal S_6(n)/L^6\)。所以 \(Y=L^{1+\epsilon}\) 已给 \(o_\xi(\mathcal Y_n)\) 的有向误差。若只知 \(M\le O(X)\)，可用 \(Y=L^{7+\epsilon}\)。这是对所需真实零纤维的逼近；有向式本身的正下界仍待证。

## 非零缺陷的单值纤维

在任意固定 \(cX\le m\le CX\) 中，要求 \(P^-(m)>X^\xi\)，其中 \(0<\xi<1/2\) 固定。对所有 \(k>0\)，一致有
\[
 \#\{m\equiv5\bmod6:\ x(m)=k,\ P^-(m)>X^\xi\}
      \ll_{c,C} X^{1-\xi}.                                                   \tag{2}
\]
不平方自由的整数一共至多 \(O(X^{1-\xi}+\sqrt X)\)，直接按 \(r^2\mid m,\ r>X^\xi\) 求和。余下 \(m\) 必为合数，可选一枚惰性素 \(r\mid m\) 并写 \(v=m/r\)。每个 \(v\le CX^{1-\xi}\) 满足
\[
             r\,[A(v)-v]+2A(v)=2(k+1).
\]
若 \(A(v)>v\)，每个 \(v\) 至多给一枚 \(r\)。若 \(A(v)=v\)，则 \(v=k+1\) 且 \(v>1\) 只含分裂素，故 \(v>X^\xi\)，相应 \(r\le CX^{1-\xi}\)。式 (2) 只涉及非零 \(k\)，在 \(k=0\) 的确切纤维为素数集合。

## 大多数共同频率的有号平均

对每个 \(Q<\ell\le2Q\) 中的素数等概率取样，然后在 \((a,b)\bmod\ell\) 上均匀取样。记
\[
 F_{n,\ell}(a,b)=\sum_qw_n(q)e\big((a x(q)+b x(t))/\ell\big).
\]
权 \(0\le w_n(q)\le1\) 位于上述两中心幂粗的中央窗。真陈左端和两个真实伴随可作任意同点掩码，不要求这些权对频率等分布。设 \(R_n\) 为这些权中的双真素质量，\(M_n=\sum w_n\)。则
\[
 \mathbf E_{\ell,a,b}|F_{n,\ell}(a,b)-R_n|^2
      \ll X^{1-\xi}M_n+\frac{L}{Q}M_n^2.                                    \tag{3}
\]
常数对所有这些权及其目标一致。所有真点对每个频率都贡献原权本身。除去它们，(2) 表明每个非原点的二元缺陷值 \((x(q),x(t))\) 的纤维至多 \(O(X^{1-\xi})\)。平方展开后，对 \(a,b\) 的正交恰选出两项的缺陷对模 \(\ell\) 相同。缺陷对在整数上全相同时用纤维上界；若二元值不同，其中非零差绝对值至多 \(O(XJ^2)\)，能同时命中的该段素模至多 \(O(L/\log Q)\) 个。段内共有 \(\gg Q/\log Q\) 素数，所以其余费用为 (3) 的第二项。

当 \(Q=L^{1+\epsilon}\) 且 \(M_n\ll_\xi\mathcal Y_n\) 时，(3) 给 \(o_\xi(\mathcal Y_n^2)\) 的相对均方。若取 \(Q=X^\theta\)，选定 \(0<\delta<\min(\xi,\theta)/5\)，则每个充分大 \(X\) 可选一组共同的 \((\ell,a,b)\)，\(a,b\) 均非零，使得除至多 \(O_\xi(X^{1-\delta})\) 个原目标外，逐个都有
\[
             |F_{n,\ell}(a,b)-R_n|\le X^{-\delta}\mathcal Y_n.               \tag{4}
\]
用 \(\mathcal Y_n\gg X/L^6\) 将 (3) 归一并对所有 \(n\) 求和，再在共同参数上取平均，最后对 \(n\) 作 Chebyshev 即得。去掉带零坐标的参数只损失有界因子。相同论证允许同时使用固定有限多份预先规定的权。没有从 (4) 得出一个已知有正下界的具体共同频率。

## 固定模相位在几乎整个真实库上相同

这一节使用原项目真左转移给出的同点库存下界 \(M_n\gg \xi^{-2}\mathcal Y_n\)，只在其允许的幂次例外以外的目标上讨论。整体库存 \(F_n(\xi)\) 同时保留固定幂粗的真 \(p,p+2,U,V\) 及两条 \(X^\xi\) 粗的中心。先选 \(\xi\)，再取充分大 \(X\)。原模型的实际质量常数对所有充分小的 \(\xi\) 一致。[真实库存及 Henriot 六变量上盖](../Chen39TrueStockTemperature.md) · [项目转移的输入](../Chen39DirichletLMeaningAudit.md)

固定 \(d\) 与 6 互素，取一个固定充分小的 \(\sigma>0\) 且 \(\xi<\sigma\)。每枚真素标
\[
      X^\xi<r\le X^\sigma,\qquad r\equiv2\bmod3,\quad r\equiv-2\bmod d
\]
若以一次幂整除 \(m\)，就给 \(d\mid A(m)\)，且 \(m\) 合。禁止 \(r\) 的单轴上界中，可以用非负乘性指示，令相应素类的权取零，其余保持为 1。每轴这批素标占真素调和密度 \(1/(2\varphi(d))\)。应用原 Henriot 的判别式一致上盖，对整库质量归一，再合并两轴和平方尾，得
\[
 \frac{\#\{q\in F_n(\xi):\ m=q,t\text{ 均合且 }d\mid(A(q),A(t))\}}{M_n}
       \ge 1-O_d(\xi^{1/(2\varphi(d))}).                                      \tag{5}
\]
平方尾在固定 \(\xi\) 后取足够大 \(X\)，可吸收进所写误差。筛乘性函数在每个素都是 0 或 1，低碰根修正保持输入的 \(\mathcal S_6(n)\)。高碰根素只除固定个 \(n+O(1)\)，\(>X^\xi\) 部分的倒数和一致为 \(o_\xi(1)\)。[Henriot 定理 5 与推论 2](https://arxiv.org/pdf/1102.1643#page=7) · [原库存的分色素标上界](../Chen39TrueStockLargeDeviations.md)

特别令 \(\Delta(q)=(q+8)A(q)-(q+2)A(t)\)。对每个固定 \(d\) 及所有 \(a\bmod d\) 同时有
\[
       M_n^{-1}\sum_{q\in F_n(\xi)} e(a\Delta(q)/d)
                     =1+O_d(\xi^{1/(2\varphi(d))}).
\]
在 (5) 的大集合上，\(2T=A(q)+A(t)-2q-10\equiv-2q-10\bmod d\)。因 2 与 \(d\) 互素，完整库存中 \(e(aT/d)\) 与 \(e(-a(q+5)/d)\) 的均值差同样趋零。因此固定模的差相位虽接近 1，贡献者可以几乎全是两枚合中心。

## 同时整除两个实际系数的一份增长模数

令 \(\mu=\log(1/\xi)\)、\(y=\mu/(\log\mu)^3,\ \epsilon=(\log\mu)^{-1/4}\)，并令
\[
 D_\xi=\prod_{\substack{5\le s\le y\\s\ {\rm 素}}}
            s^{\left\lfloor(1-\epsilon)\mu/[2(s-1)]\right\rfloor}.
\]
则
\[
 \log D_\xi=(\tfrac12+o(1))\mu\log\mu.
\]
求和用 \(\sum_{s\le y}\log s/(s-1)\sim\log y\)；取下整的总费至多 \(\vartheta(y)=O(y)\)。固定一个足够小的 \(\xi\) 再取 \(X\) 充分大，在相同的实际好库上有
\[
 \frac{\#\{q\in F_n(\xi): q,t\ {\rm 均合},\
                  D_\xi\mid(A(q),A(t))\}}{M_n}
       \ge 1-O\!\left(\exp[-c(\log\mu)^{5/2}]\right).                        \tag{6}
\]

具体地，令 \(I_s(m)\) 计 \((X^\xi,X^\sigma]\) 中的相异惰性素标 \(r\mid m,\ r\equiv-2\bmod s\)。在 \(0\le z\le1\) 时，给此类素标权 \(z\) 的 Henriot 上盖，对每个轴及每个 \(s\le y\) 给
\[
 \mathbf E z^{I_s(m)}\ll
       \exp\{(z-1)\mu/[2(s-1)]\}.
\]
常数可绝对一致，因所有素因子权不超过 1，Henriot 输入、原几何权及碰根损失不依赖 \(s,z\)。素带内的调和估计取固定 \(\xi\) 后对有限个 \(s\le y\) 一起令 \(X\) 足够大，\(\log(\sigma/\xi)=\mu+O(1)\) 的常数损失一致。取 \(z=1-\epsilon\)，用 \(I(1-\epsilon)\ge\epsilon^2/2\)，每个 \(s\) 不达所需次数的概率至多 \(C\exp(-c\epsilon^2\mu/s)\)。在 \(s\le y\) 上，指数至少 \(c(\log\mu)^{5/2}\)，可支付全部 \(s\) 与两轴的合并。扣去平方尾后，每枚相异素标各给一次 \(s\mid A(r)\)，所需的重数遂全部累积到 \(A(m)\)。这证明 (6)。

(6) 的模数随 \(\xi\) 增长，充分大的 \(X\) 可依赖 \(\xi\)。式 (3) 的大多数频率平均则让素模随 \(X\) 增长。两个量词分别刻画了低模假阳性和能逼近实际素数质量的有号抵消。冻结题仍需后者在绝大多数目标上的实部正下界。
