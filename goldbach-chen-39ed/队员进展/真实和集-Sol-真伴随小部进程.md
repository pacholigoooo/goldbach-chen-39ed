# 两条真伴随的小因子总乘积

在 .300482 实际差六库中，两条右伴随的**完整小因子部分**可以同时装入小模数。先固定原真左粗界。存在固定 \(\kappa,\gamma_0,\tau,\rho,c>0\)。对于足够小的每个固定 \(0<\xi<\gamma_0\) 和全部充分大的 \(X\)，除 \(O_\xi(X^{1-\rho})\) 个冻结目标外，每个好 \(n\) 的每个中央右子窗 \(H\ge X^{1-\tau}\) 有至少 \(cH\mathfrak S_6(n)/[\xi^2(\log X)^6]\) 个见证。保留 \(p=n-q\) 真陈、\(q\) 真素、\(t=q+6\) 为实际平方自由 \(P_2\) 且其每枚因子 \(>X^{.300482}\)。记 \(U,V\) 为 \(q+2,q+8\) 剔除轮强制的一枚 5 后的两条实际整数，均平方自由且 \(X^\xi\)-粗。

定义 \(U_\gamma=\prod_{\ell\mid U,\,\ell\le X^\gamma}\ell\)，\(V_\gamma\) 同义。所有这些见证可再要求同时满足

\[
\log_X U_\gamma,\ \log_X V_\gamma
\ \ll\ \gamma\bigl(1+\log(2+\log(\gamma_0/\gamma))\bigr)
\qquad(\xi\le\gamma\le\gamma_0),                              \tag{1}
\]

以及 \(U_{\gamma_0}V_{\gamma_0}\le X^{\kappa/2}\) 且 \((U_{\gamma_0},V_{\gamma_0})=1\)。这样可以一次冻结两条伴随在截止 \(X^{\gamma_0}\) 以下的全部真实因子。剩余两个商分别是 \(X^{\gamma_0}\)-粗的真实整数。这里的下界不要求 \(t\) 真素或两个剩余商具备指定因子数。 [原库存及一致主量](真实和集-Sol-实际伴随因子轮廓.md#保住真实分母里的-xi-2) · [幂次物理窗](真实和集-Sol-差六幂短物理窗.md)

## 单个实际标签的上界

固定原目标、轮及物理子窗。原真实库存的下界为 \(c_0\mathcal M\)，其中

\[
\mathcal M=\frac{H\mathfrak S_6(n)}{\xi^2(\log X)^6}.
\]

下界常数 \(c_0\) 对充分小的固定 \(\xi\) 一致，起算点可依赖 \(\xi\)。这是同一六根条件的原正量，真左自身的固定粗界先于 \(\xi\) 选定。短色散的固定幂余量来自原几何箱和低模范围，\(X^\xi\) 的高低分界越小不降低这些既选余量。选定 \(\xi\) 后，涉及 \(X^{-\xi}\) 的删项只需任意对数节省。

令 \(Z=X^\xi\)。若 \(d\le X^\kappa\) 平方自由且每枚素因子大于 \(Z\)，对真实 \(d\mid U\) 的库存子列有

\[
\#\{q\text{ 在原库存}:d\mid U\}\ \le C_0\mathcal M/d .               \tag{2}
\]

\(V\) 同样。若同时给 \(d_1\mid U,d_2\mid V\)，\((d_1,d_2)=1\)、\(d_1d_2\le X^\kappa\)，右边的 \(d\) 可取 \(d_1d_2\)。若共有一枚大于 \(Z\) 的素，两个实际整数对应的原式相差 6，因而该支为空。

确实，给定真实标签只加一个模 \(1050d\) 的进程。去 5 的式子仍以同一根 \(q\equiv-s\bmod d\) 指定，\(5\nmid d\)。在新进程对 \(\ell\le Z\) 的六个实际根，以及 \(Z<\ell\le X^\omega\) 的四个固定正幂粗根 \(p,p+2,q,t\) 合取正上筛，\(\omega>0\) 固定得比真左粗界及 .300482 小。两带采用有限块的上权，预留总模级 \(X^\nu\) 使 \(H/d\gg X^\nu\)，然后取足够小的 \(\omega\) 与 \(\xi<\omega\)。原两色乘积为

\[
\asymp \frac{\mathfrak S_6(n)}{(\log Z)^2(\log X)^4}.
\]

对于 \(\ell\nmid1050d\)，新变量的模 \(\ell\) 映射为置换，六、四根碰撞数与物理原式一致。四根和六根的非平凡碰撞素在 \(\ell>Z\) 的归一积之比有统一界，由判别式的固定次数和 \(\sum_{\ell\mid D,\,\ell>Z}1/\ell\ll L/Z\) 得到。删 \(\ell\mid d\) 的局部因子费用至多 \(\exp(O(\kappa/(\xi Z)))\)。筛的 class 数端点误差 \(\ll X^{\nu+o(1)}\)，相对 \(H/d\) 有固定幂余，故 (2) 的 \(C_0\) 在充分大的 \(X\) 上不随低截止增长。所有计数均保真实 \(q\) 的范围，使用上筛时可以舍掉其余真秩条件。

## 不同真素标签的矩

令 \(L=\log X\)，\(\xi<\gamma\le\gamma_0\)。对一条 \(U\) 写 \(w_\ell=\log\ell/L\)，只遍历 \(Z<\ell\le X^\gamma\)。若 \(S=\log_X U_\gamma\ge A'\gamma\) 而 \(k\le A'/4\)，则

\[
\sum_{\substack{\ell_1,\dots,\ell_k\mid U_\gamma\\
                  \ell_i\ {\rm 互异}}}w_{\ell_1}\cdots w_{\ell_k}
\ \ge\ \prod_{i=0}^{k-1}(S-i\gamma)
\ \ge\ (3A'\gamma/4)^k.                                          \tag{3}
\]

依次挑不同实际素因子时，已取的第 \(i\) 个前缀最多消耗 \(i\gamma\)，所以 (3) 逐行成立。若 \(k\gamma\le\kappa\)，每组标签的真实乘积可用于 (2)，并由 Mertens 得

\[
\sum_{q\text{ 在库存}}\ \sum_{\ell_i\ {\rm 同上}}
       w_{\ell_1}\cdots w_{\ell_k}
\ \le C_0\mathcal M\left(\sum_{\ell\le X^\gamma}
           \frac{\log\ell}{L\ell}\right)^k
\ \le C_0\mathcal M(C_1\gamma)^k .                                \tag{4}
\]

因此坏点至多 \(C_0\mathcal M(4C_1/(3A'))^k\)，\(V\) 同样。更一般地，对同一固定小 \(\gamma\) 与 \(b\ge4\gamma\)，取 \(k=\lfloor\min(b/4,\kappa/2)/\gamma\rfloor\)。实际 \(S\ge b\) 的点至多 \(C_0\mathcal M(4C_1\gamma/(3b))^k\)。例如 \(P^+(U)\le X^\gamma\) 时 \(S=1+O(1/L)\)，因而该部分支的上界为

\[
O\!\left(\mathcal M\exp\{-c_1\gamma^{-1}\log(1/\gamma)\}\right)
\]

对充分小的固定 \(\gamma\) 成立，常数独立于更小的固定 \(\xi\)。

取 \(\gamma_j=\gamma_0\,2^{-j}\) 直到最后一个不小于 \(\xi\)。取 \(A_j=A+8\log(j+2)\)，\(k_j=\lfloor A_j/4\rfloor\)。先把 \(A\) 定得使 \(\sum_{j\ge0}2C_0(4C_1/(3A_j))^{k_j}\le c_0/2\)，再取小固定 \(\gamma_0\) 使所有 \(k_j\gamma_j\le\kappa\) 且 \(2A_0\gamma_0\le\kappa/2\)。删掉两个实际任意尺度上 \(S>A_j\gamma_j\) 的点，仍有至少 \(c_0\mathcal M/2\)。每个中间 \(\gamma\) 由较大一格 \(\gamma_j<2\gamma\) 装住，得 (1)。在 \(j=0\) 两个真小部相乘至多 \(X^{2A_0\gamma_0}\)，由相差固定 6 得互素。原 \(\Omega\) 始终按重数，其平方自由删项在此前已支付。这里只删见证，同一个好目标及所有短窗的原例外集可照用。
