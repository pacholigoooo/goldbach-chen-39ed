# 粗素积旋转异常导子的半级平均

记 \(L=\log X\)，\(D=X^{1/2-\varepsilon}\)。母序列 \(f\) 是有限份固定秩真素积，各因子 \(>X^\eta\)，可保留固定比例物理积窗、排序和固定有限个指数线性不等式。真实固定秩标签重数有界。令 \(\chi\) 是实异常零的本原二次角色，导子 \(r\le X^\nu\)，取 \(\nu\) 足够小于 \(\eta,\varepsilon\)。由 Siegel 无效下界，若 \(1-\beta=O(1/L)\)，则固定任意 \(H>0\) 均有 \(r\gg_H L^H\)。本节若 \(K(m)=\chi(A m+B)\) 的乘性 Fourier 系数在模 \(r\) 的单位群上均为 \(O(r^{-.2})\)，则对固定任意 \(A_0,C>0\)，
\[
 \sum_{d\le D}\tau(d)^C \max_{(a,d)=1}
 \left|\sum_{m\equiv a\ (d)} f(m)K(m)\right|
 \ll_{A_0,C} X L^{-A_0}.\tag{1}
\]
外侧可保留真实物理积窗或其两个端点。这里 \(f\) 的形状不是任意有界掩码。小导子一步仍需要可以冻结其余各素，并在最后一枚真素的一个区间或有界份区间上用 Gallagher。

## 逐模非本原核的精确恒等式

对模 \(d\) 角色 \(\psi\)，令 \(\psi^*\) 表示诱导它的本原角色。定义
\[
 \mathcal K_d(m;a)=\frac1{\varphi(d)}\sum_{\psi\bmod d}
        \overline{\psi(a)}\psi^*(m).
\]
逐完整素数幂块 \(\ell^b\Vert d\) 分解。当 \(m\) 是该块单位时，本原值和原值相同，正交给普通余类指标。当 \(\ell\mid m\) 时，仅该块的主角色由导子 1 诱导，并给 \(1/\varphi(\ell^b)\)。因此
\[
 \mathcal K_d(m;a)=\prod_{\ell^b\Vert d}
  \left(\mathbf 1_{m\equiv a\ (\ell^b)}+
           \frac{\mathbf1_{\ell\mid m}}{\varphi(\ell^b)}\right)
 \ge \mathbf1_{m\equiv a\ (d)}.\tag{2}
\]
展开误收项时，选择由完整素数幂块组成的单位因子 \(e\Vert d\)、\(e>1\)。条件是 \(\mathrm{rad}(e)\mid m\) 和 \(m\equiv a\pmod{d/e}\)。两者合成一条模 \(\mathrm{rad}(e)d/e\) 的 CRT 进程。若该项有实际母点，母积分解的粗性给 \(\mathrm{rad}(e)>X^\eta\)。对有号 \(fK\) 仍可在差核非负后按绝对值上数，得到
\[
 \frac1{\varphi(e)}\sum_{\substack{\mathrm{rad}(e)\mid m\\m\equiv a\ (d/e)}}|f(m)K(m)|
 \ll X^{o(1)}\left[\frac Xd\frac{e/\varphi(e)}{\mathrm{rad}(e)}
                          +\frac1{\varphi(e)}\right].
\]
对所有 \(e\Vert d\) 及 \(d\le D\) 带 \(\tau(d)^C\) 求和，费用 \(O(X^{1-\eta+o(1)}+D X^{-\eta+o(1)})\)。不需要假设 \(d\) 平方自由。若改写成原约化类主项，主角色所多计的 \(\frac1{\varphi(d)}\sum_{(m,d)>1}|f(m)K(m)|\) 也可按大素因子求和，总代价 \(O(X^{1-\eta+o(1)})\)。不能把所有诱导角色的互素错误先逐角色综合取绝对值再重复支付。

## 按最终本原导子切分

在 (2) 的角色展开之后写 \(d=sv\)，其中 \(s\) 为 \(\psi^*\) 的导子。用 \(\varphi(sv)\ge\varphi(s)\varphi(v)\)、\(\tau(sv)^C\le\tau(s)^C\tau(v)^C\)，先付 \(\sum_{v\le D}\tau(v)^C/\varphi(v)\ll L^{O_C(1)}\)。母列在模 \(r\) 上均为单位。用 \(K(m)=\sum_{\rho\bmod r}\widehat K(\rho)\rho(m)\)。若 \(\psi_s^*\rho\) 的最终本原导子及角色为 \(c,\zeta_c\)，则在母列上 \(\psi_s^*(m)\rho(m)=\zeta_c(m)\)。这是因为 \(\ell\mid r\) 的所有 \(m\) 都是单位，\(\ell\nmid r\) 的本原导子幂没有变化。合并后因此不再付非单位余项。

给定 \(s,c,\zeta_c\)，两角色相乘并提升到 \([s,r]\) 的同态核大小为 \(\varphi((s,r))\)，这是从两边都能提升的模 \((s,r)\) 角色群的大小。要求 \(\psi_s\) 本原则只缩小纤维。给定 \(c\) 后，\(\ell\nmid r\) 的 \(s\) 幂次完全由 \(c\) 决定。若 \(\ell\mid r\) 且 \(v_\ell(c)>v_\ell(r)\)，则 \(v_\ell(s)=v_\ell(c)\)，因为低导子角色不能取消高导子的局部非平凡性。余下 \(s\) 幂次在 \(r\) 的对应幂次以内，故至多 \(\tau(r)\) 个 \(s\)，且 \(s\mid rc\)。

**小导子。** 当 \(c\le r^2L^B\)，由 \(s\le r^3L^B\) 和 \(\varphi((s,r))/\varphi(s)\le1\)，最终每个角的总系数至多 \(r^{-.2+o(1)}L^{o(1)}\)。将 Gallagher 的导子阈取到 \(\max(r^2L^B,e^{2\sqrt L})\)。最后一枚素数的尺度为 \(Y\ge X^\eta\)，前一阈值小于 \(Y^{1/7}\)。把 Gallagher 式中的主角和至多一个异常角加回，该层所有本原角的区间绝对一阶仍为 \(O(Y)\)；无需该较短素数尺度上辨出的异常角恰是原 \(\chi\)。固定其余 \(k-1\) 枚真素后，\(Y\ll X/(p_1\cdots p_{k-1})\)。由真素调和和或其整数上盖得到 \(XL^{O(1)}\) 的母列无权一阶。乘回小系数，并用无效的 \(r\gg_H L^H\)，给任意对数节省。[Gallagher–GT Lemma 7.4](https://arxiv.org/html/2508.16400v2#S7.SS2)

**大导子。** 现在 \(r^2L^B<c\le rD\)。对最终角的系数上界可用
\[
 r^{-.2}\sum_s\frac{\tau(s)^C\varphi((s,r))}{\varphi(s)}
 \ll \frac{r^{.8+o(1)}\tau(c)^C}{\varphi(c)},
\]
其中 \(\varphi((s,r))/\varphi(s)=\varphi(r)/\varphi([s,r])\le\varphi(r)/\varphi(c)\)。对 \(c\asymp Q\) 的普通本原角一阶，秩至少二时把素积拆成两组长度均 \(\gg X^\eta\) 的系数。乘法大筛和 Cauchy 分别应用到两组，除以 \(Q\)，给
\[
 L^{O(1)}X\bigl(Q^{-1}+Q/\sqrt X+X^{-\eta/2}\bigr).
\]
真实物理端点和排序可先分二倍盒，再用分离的 Perron 权；固定有限个指数线性边界在取固定有理系数时亦作同样处理，截取只花对数。秩一用 Vaughan 的普通本原一阶，第三项可取 \(X^{-1/14+\delta}\)，去素数幂所花 \(O(QX^{1/2}L^{O(1)})\) 并入第二项。高段此处全是普通本原一阶，没有扭角色的 Type I。取足够小的 \(\delta'>0\) 以 \(\tau(c)^C\ll_{\delta'}Q^{\delta'}\) 支付除数权。首项因 \(Q>r^2L^B\) 有任意指定的对数节省，后两项由 \(Q\le rD\) 和 \(\nu\ll\min(\eta,\varepsilon,1/14)\) 留固定正幂。合并所有盒、\(v\) 和 (2) 的余项即得 (1)。[Vaughan 原本原角色均值](https://personal.science.psu.edu/rcv4/personal/Publications/s2-10-2-153.pdf) · [HBL 定阶真素积的进程平均](https://arxiv.org/pdf/1504.00533#page=10)

## 两母坐标的共同好符号选择

在 A 支 \(q=5U-8=V-2\)，B 支 \(q=5U-2=V-8\)。对左 \(p=n-q\)，两母坐标中的截距集合都是 \(\{n+2,n+8\}\)，对 \(p+2\) 是 \(\{n+4,n+10\}\)，斜率为 \(-5,-1\)。两组间的差只有 \(2,4,8\) 的绝对值。除固定素 2、5 外，异常导子的同一素数不能在两组都坏。取两母坐标共同的坏素积 \(B_0,B_2\)，有 \(B_0B_2\mid r\) 在去掉固定素数后成立，故可为两母坐标同时选同一个方向，具有 \(\gg\sqrt r\) 的共同好导子。

对好素 \(\ell\) 的 Fourier 系数，单位变元 \(z=-Am/B\) 把局部系数化为 Gauss–Jacobi 和除以 \(\ell-1\)，其模至多 \(\sqrt\ell/(\ell-1)\)。其余局部至多 1。所以全局每个系数 \(\ll r^{-1/4+o(1)}\)，足以用于 (1)。若从有号和推恰半符号计数，先在真实库存上确认 \(p,p+2\) 的原粗阈大于 \(r\)，这样 \(\chi\) 才没有零值并可用 \((1\pm\chi)/2\)。[原始 Gauss 和与 Fourier 展开](https://dlmf.nist.gov/27.10)
