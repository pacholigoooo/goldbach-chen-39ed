# 39ed 中心长除数的真素超平方根块

固定 $W=30$ 或 $210$，取 $(a,W)=(5a-2,5W)=1$。保留原物理窗 $I=(u_0,u_1]\subset[cX,CX]$、$u\equiv a\pmod W$ 及 $v=5u-2$。令 $\vartheta_*(u)=1_{\mathbb P}(u)\log u$，$D=\lfloor\sqrt X/\log^5X\rfloor$。这里估计反转长项中一段真正的 $d>D$，并允许将余因子再截到任意一个真实区间 $(M_0,M_1]$。[反转及其原有预算](39ed-B支中心同点与反向余项.md)

## 一段真长项的无条件估计

定义 $\mathcal D_X$ 为能写成 $d=e p\ell$ 且满足下列条件的整数。$p,\ell$ 都是素数，且 $e$ 与 $W$ 互素并避开两条标签带的全部素因子。

| 因子 | 下端指数（开） | 上端指数（闭） |
| --- | ---: | ---: |
| $p$ | $.02990$ | $.02995$ |
| $\ell$ | $.07790$ | $.07795$ |
| $e$ | $.39225$ | $.39235$ |

每个 $d$ 的标签分解唯一，保留 $\mu(d)=\mu(e)$。整段满足 $X^{.50005}<d\le X^{.50025}$，对应 $X^{.49975}\ll m=(5u-2)/d\ll X^{.49995}$。因此对任意固定 $B$，这确实是 $L_{D,B}$ 的一部分。保留每个实际 $d$ 一次，对任何 $A>0$ 有

$$
\sum_{d\in\mathcal D_X}\mu(d)
 \sum_{\substack{u\in I,\ u\equiv a\ (W),\ d\mid 5u-2\\
                 \max(B,M_0)<(5u-2)/d\le M_1}}
 \vartheta_*(u)\log\!\left(\frac{5u-2}{d}\right)
\ll_{A,W,c,C} \frac{X}{(\log X)^A}.
$$

上界对物理窗在固定比例范围内的两个端点及可选的余因子区间统一成立，空窗按零计。以下给出所用公开定理和推导。有理指数与 CRT 前缀兼容已严格编译。[有理证书与 CRT](Chen39LongDivisorMaynardBox.lean)

## Maynard 定理 1.2 与两个移动端点

对 $\pi_t(q,r)-\pi(t)/\varphi(q)$ 用 Maynard III 定理 1.2。它直接估计真素数，外层对 $q_1,q_2$ 求和并取一次约化前缀 $b\bmod q_1q_2$ 的最大值，内层再对 $q_3$ 求和，并允许完整根 $r\bmod q_1q_2q_3$ 在保持此前缀的条件下变化。每项都是绝对误差。令正文的参数 $x=t$，取

$$
\delta=.0005,\qquad (Q_1,Q_2,Q_3)=(t^{.3925},t^{.0300},t^{.0780}).
$$

三个上端指数和为 $.5005$ 与 $1/2+\delta$ 相等；第二因子要求 $.0200<.0300<.0465$，第三要求 $.0760<.0780<.0800$。模取 $(q_1,q_2,q_3)=(We,p,\ell)$。由于 $t\asymp X$，三处严格余量都吸收固定因子 $W$ 与端点比例。定义 $r_d$ 为 $u\equiv a\bmod W,\ 5u\equiv2\bmod d$ 的 CRT 根。$d$ 与 $W$ 互素，且由 $5\mid W,\ 2\mid W$ 知 $r_d$ 约化。先约到 $We p$ 时，同一 $(e,p)$ 的所有 $\ell$ 给同一个 $b$。对整个所选集合，

$$
 E_d(t)=\pi(t;Wd,r_d)-\frac{\pi(t)}{\varphi(Wd)},\qquad
 \sum_{d\in\mathcal D_X}|E_d(t)|\ll_A X(\log X)^{-A}
$$


余因子截断后，$d$ 行的真正 $u$ 窗为

$$
 I_d=
 \left(\max\{u_0,(d\max(B,M_0)+2)/5\},
       \min\{u_1,(dM_1+2)/5\}\right].
$$

定理的共同端点足够处理每行独立的 $I_d$。在 $[cX,CX]$ 取间距 $h=X/\log^K X$ 的网格；同一网格点用上述绝对误差。两相邻节点之间，真素计数之增量至多同余整数的个数 $h/(Wd)+1$，参考计数之增量至多 $(h+1)/\varphi(Wd)$。所以汇总挪动的代价 $\ll h\log X+X^{.50025}$，用到 $\sum_{d\le T}1/\varphi(d)\ll\log(2T)$。多买对数指数后得到 $\sum_d\sup_{t\in[cX,CX]}|E_d(t)|\ll_A X/\log^A X$。如 $\pi$ 采用严格小于的约定，可对整数端点加一个固定分数来保持准确的左开右闭。用 $w_d(t)=\log t\cdot\log((5t-2)/d)$ 分部求和，$\|w_d\|_\infty+\mathrm{Var}(w_d)=O(\log^2 X)$，于是总误差仍可取任意对数节省。留下的准确参考项是

$$
\frac1{\varphi(W)}\sum_{\substack{t\in I\\t\ {\rm prime}}}\log t
\sum_{\substack{d\in\mathcal D_X\\t\in I_d}}
 \frac{\mu(d)}{\varphi(d)}
 \log\!\left(\frac{5t-2}{d}\right).
$$

外层可直接使用离散真素参考库存，无需将它换成连续 PNT 主量。

## 参考项的同点消去

先在固定 $p,\ell,t$ 上求 $e$。条件 $t\in I_{ep\ell}$ 将 $e$ 截到

$$
 \frac{5t-2}{p\ell M_1}\le e<\frac{5t-2}{p\ell\max(B,M_0)}
$$

和原 $e$ 带的交。权 $\log((5t-2)/(ep\ell))$ 的上确界与总变差均为 $O(\log X)$。对任一子区间 $J$，令 $\mathcal P$ 为两条标签带内所有素数的乘积。精确容斥给出

$$
\sum_{\substack{e\in J\\(e,W\mathcal P)=1}}\frac{\mu(e)}{\varphi(e)}
=
\sum_{\substack{g\mid\mathcal P\\g\le\sup J}}
\frac{\mu(g)^2}{\varphi(g)}
\sum_{\substack{n\in J/g\\(n,Wg)=1}}\frac{\mu(n)}{\varphi(n)}.
$$

如果 $g$ 从两带分别使用 $i,j$ 枚素数，$g\le X^{.39235}$ 强制 $.02990i+.07790j\le.39235$。有理证书据此给 $.02995i+.07795j\le.38975$，且 $i\le13,j\le5$。所以 $J/g$ 的下端至少为 $X^{.00250}$。固定 $W$ 的 Mertens 估计

$$
\sum_{\substack{n\le y\\(n,W)=1}}\frac{\mu(n)}{\varphi(n)}
 \ll_{A,W}(\log y)^{-A}
$$

在每个子窗两端均为 $O_A((\log X)^{-A})$。证明可用 $\sum_{n\le y}\mu(n)\ll y e^{-c\sqrt{\log y}}$ 分部求和，再用 Euler 商
$(1-p^{-s}/(p-1))/(1-p^{-1-s})$ 把 $\mu(n)/\varphi(n)$ 写为 $\mu(n)/n$ 与一个绝对可和系数的卷积。后者系数以 $n^{1/4}$ 加权仍可和。先算到 $r\le\sqrt y$ 再付尾项即可。由 $\varphi(pn)\ge(p-1)\varphi(n)$，删去 $(n,g)>1$ 的附加误差至多

$$
 O\!\left(\log X\sum_{p\mid g}\frac1{p-1}\right)
 =O\!\left(X^{-.02990}\log X\right).
$$

所有 $g$ 系数的绝对和由 $\prod_{p\mid\mathcal P}(1+1/(p-1))=O(1)$ 控制。于是 $e$ 的子区间和一致有任意对数节省，带剩余的对数权时仍可分部求和。再对 $p,\ell$ 付 $\sum1/(p-1)=O(1)$ 并乘外层 $\sum_{t\le CX}\log t\ll X\log X$，参考项也获得所需的节省。[Mertens 函数的原始速率来源](https://arxiv.org/abs/2208.06141) · [有限幂次间隔证书](Chen39LongDivisorMaynardBox.lean)

也可用较短的对数稀疏方案。取 $p,\ell$ 在以上下端为起点的单个二倍窗，$e\in(X^{.39225},X^{.3924}]$，先按所有标签分解计。固定 $p,\ell$ 只需删 $e$ 被这两枚特定素数整除的微量，标记参考项由固定模 Mertens 支付。恢复每个 $d$ 一次时，任何过计的标记都使 $e$ 至少还有一枚带内素因子。两个既有带标签各给 $O(1/\log X)$，额外标签再给 $O(1/\log X)$，剩余 $e$ 的倒数和及 $\log m$ 各至多 $O(\log X)$。乘 $\sum_{t\le CX}\vartheta_*(t)\ll X$，重复的绝对费用为 $O(X/\log X)$。两种方案都覆盖正幂宽的实际 $d$。

对第一种正幂宽方案，取消额外的 $m$ 截断并取 $u_1-u_0\asymp X$ 时，真权绝对量其实是 $\asymp_W X\log^2 X$。在 $e$ 带的每个完整二倍窗 $(Y,2Y]$，先保留与 $W$ 互素者，再删平方因子和两个标签带。模计数给出的删除比例至多 $\sum_{p\ge7}p^{-2}+\sum_{p\mid\mathcal P}p^{-1}+o(1)$。第一项小于 $1/6$，第二项的极限小于 $.003$，平方与标签的端点误差分别为 $O_W(\sqrt Y)$ 与 $O_W(X^{.07795})$。因此每个二倍窗给 $\gg_W1$ 的 $\mu(e)^2/\varphi(e)$ 质量，整个 $e$ 带给 $\asymp_W\log X$。两个标签各给正常数。将 $\mu(d)$ 改为 $|\mu(d)|$ 后，真素 AP 误差同样可付，外层真素对数总和为 $\asymp X$ 且 $\log m\asymp\log X$，即得该绝对量。[已编素数幂带倒数极限](../Chen39SwitchedPrimeBands.lean#L34)

## 未覆盖的权和固定素对的强度

- 当 $d$ 本身为素数，$Wd$ 的任何整数三拆只会把这枚大素数分给一侧。这里三个允许因子指数均小于 $.50005$，故同一区间的素数 $d$ 留在余项。Lichtman 2026 预印本明确陈述的是 $\sum_{p\le X}\mu(p+2)$ 的相对对数节省。其命题 7.1 带粗糙 Möbius 卷积臂及 $\mu(mn+1)$ 的典型因子条件，和本问题的 $\mu((5u-2)/m)$、$m$ 随 $X$ 增长及定轮还有距离。[Lichtman 定理 1.2、命题 7.1](https://arxiv.org/pdf/2611.28392)

整体仍需控制该块补集的真实 $\log m\,\mu(d)\vartheta_*((md+2)/5)$。在已经核过的原窗反转预算下，如果同一固定 $W,a$ 行上能给出 $L_{D,B}\ge -(1-\eta)H$、$\eta>0$，则从 $\sum_{u\in I}\vartheta_*(u)\vartheta_*(5u-2)\ge\eta H$ 立刻得到 $\gg H/\log^2 X$ 个固定斜率真素对。上面付清的单块可从该目标中扣除，其余超平方根母区间仍须给出有号下界。[原反转预算与正门槛](39ed-B支中心同点与反向余项.md)
