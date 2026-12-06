# 模数增长时统一的短窗真陈供给

令 \(\theta_0=9707/10000\)、\(\lambda=\theta_0-1/2=0.4707\)、\(k=\lambda/6=0.07845\)，\(L=\log X\)。沿主稿用
\[
 G(D)=\prod_{\substack{\ell\mid D\\ \ell>7}} (1-1/\ell)^{-1}.
\]
称 \(r\bmod D\) 相容，当且仅当 \(\gcd(r(r+2),D)=1\)。以下都数真素数 \(p\)，保留 \(p+2\) 平方自由、按重数至多两枚因子且最小素因子至少 \(X^k\)。

**多对数模数。** 任意固定 \(B_0>0\)、\(0<\eta\le1\)，所有充分大的 \(X\)，对每个 \(D\le L^{B_0}\)、每个相容类及每个 \(y\in[X,2X]\)、\(\eta X^{\theta_0}\le H\le X^{\theta_0}\)，区间 \((y,y+H]\) 中满足 \(p\equiv r\bmod D\) 的上述真陈素数有
\[
 \gg \frac{H G(D)^2}{D L^2}.                                      \tag{1}
\]
允许任意素数幂模数。

**幂级模数。** 设 \(\theta_0<\theta\le1\)、\(0<\kappa\le\theta-\theta_0\)，固定 \(A_0>0\)、\(0<\eta\le1\)。在 \(D\le2X^\kappa\) 中有同一个例外集 \(\mathcal E\)，使 \(\sum_{D\in\mathcal E}1/D\ll L^{-A_0}\)。每个保留的 \(D\) 同时对全部相容类、\(y\in[X,2X]\) 和 \(\eta X^\theta\le H\le X^\theta\) 满足 (1)。因而对每个 \(1\le M\le X^\kappa\)，在 \([M,2M]\) 中的例外数为 \(O(M/L^{A_0})\)。特别可取 \(\theta=0.98,\ \kappa=0.0093\)。

## 任意模数的短均值与加权

Wu 2004 年 Lemma 2.4 带平方自由权，只直接覆盖平方自由总模。Matomäki 2007 年 Lemma 3 从 Wu 1993 年定理 2 引出同样参数的无权式，明确对全部 \(q\le Q\) 求和。它计真正的素数，并把约化余类、窗位置和窗长的最大值放在每个模数内部。可用 \(q\le X^{\theta-1/2}L^{-C}\) 及
\[
 m\le X^{(5\theta-3)/2-\epsilon_{\rm BV}},
 \qquad \epsilon_{\rm BV}=0.002 .
\]
将 \(y\in[X,2X]\) 分为 \([X,3X/2]\) 和 \((3X/2,2X]\)，分别用基准 \(3X/2+4\)、\(2X+4\)。这样 \(y\) 与 \(y+2\) 同时落在该引理的允许半窗内。两次最大值合计只多绝对常数。Matomäki 在同文 Proposition 7 的证明中用过总模 \(4d\) 和依基准变化的特征权。[Matomäki Lemma 3](https://www.impan.pl/shop/en/publication/transaction/download/product/82095#page=3) · [Matomäki Proposition 7](https://www.impan.pl/shop/en/publication/transaction/download/product/82095#page=6) · [Wu Lemma 2.4](https://www.impan.pl/shop/en/publication/transaction/download/product/82961#page=7)

设 \(H_0=X^\theta\)，记 \(E_f(q)\) 为上述两种位置下实际乘积 \(mv\) 的最大进程偏差，母量为
\[
 \frac1{\varphi(q)}
   \sum_{(m,q)=1}f(m)
    \left[\operatorname{li}\!\left(\frac{y+h}{m}\right)-
          \operatorname{li}\!\left(\frac{y}{m}\right)\right].
\]
这里只用 \(f(1)=1\) 的单素权，以及下节的固定、有界、其余 \(m\) 都是 \(X^k\) 粗的六条切换权。每个整数 \(n\asymp X\) 的 \(X^k\) 粗因子至多 \(2^{O(1)}\) 个，因为 \(n\) 含至多 \(\log(O(X))/(k\log X)\) 枚这样的素因子，按重数计。因此真实乘积的底数重数有绝对上界。这给出
\[
 E_f(q)\ll H_0/q+1+
                 \frac{H_0}{\varphi(q)L}\sum_{m\le O(X^{1-k})}\frac1m
       \ll H_0/\varphi(q).
 \tag{2}
\]
最后一步用 \(q\le H_0\)。Matomäki 的端点是左闭右开，换成本稿的左开右闭至多改两枚整数的有界重数。无权求和多 \(O(Q)\)，因 \(Q\ll H_0 X^{-1/2}\)，仍有任意固定对数节省。

对任意固定 \(C_0>1\)，用柯西不等式和
\[
\sum_{q\le Q}\frac{C_0^{2\omega(q)}}{\varphi(q)}
\le\prod_{\ell\le Q}
   \left(1+C_0^{2}\frac{\ell}{(\ell-1)^2}\right)\ll L^{C_0^2}
\]
可由无权均值推出
\[
 \sum_{q\le Q} C_0^{\omega(q)} E_f(q)\ll_{A,C_0} H_0/L^A.          \tag{3}
\]
在无权式中先取更大的对数节省指数。这一步所用的平凡界来自整数底数重数。对每个 \(m\) 单独付一个端点再求和会产生 \(O(X^{1-k})\) 的逐模误差，无法用于同一加权。

## 先固定换序权再扫描全部短窗

用上轮短窗权的全部参数。令 \(k_2=0.111,\ \sigma_2=0.271,\ \sigma_1=0.313,\ \rho=\lambda/2\)。所有标记和截断都以 \(X\) 为基准。在第 7 至 10 项的标记界中把 \(y+h+2\) 放宽到固定上沿 \(U_*=4X\)。这四项在逐点不等式中都带负号，所以放宽后仍是合法下界。第 5、14 项的乘积界由 \(X^{\lambda-2k}\) 决定。数值主项只会看到 \(\log U_*/\log X=1+O(1/L)\)。[先前的权和标记区域](Chen39WuShortTargets.md#固定进程与短区间陈权)

对六个负的切换项 \(7,8,9,10,13,14\)，写实际伴随 \(p+2=mv\)，\(v\) 是一枚未标记素因子。第 7 至 10 项的标签乘积小于 \(U_*^{2/3}\)，第 13、14 项的标签乘积至多 \(X^{0.5358}\)，所以每个 \(p+2>X\) 都有未标记因子。若有 \(j\) 枚未标记素因子，按 \(1/j\) 计每种选法。若标记元组的积为 \(e\)，余因子粗切为 \(z\)，则 \(f_i(m)\) 对该元组的贡献为
\[
 \frac{1}{1+\Omega(m/e)}
\]
条件是 \(e\mid m\)、\(m/e\) 的素因子都至少 \(z\)、\(mz\le U_*\)。可限制 \(m\) 平方自由以保留每个原平方自由点的选法。标记元组及 \(m\) 的取值全部以 \(X\) 决定。由于 \(z\ge X^k\)，有 \(m\ll X^{1-k}=X^{0.92155}\)，在最短的 \(\theta_0\) 下也严格小于均值输入的上限 \(X^{0.92475}\)。枚举同一 \(m\) 的标记元组只有绝对有界多种。

筛 \(mv-2\) 时让 \(v\) 跑完整 \((y+2,y+h+2]\) 的乘积窗。每个原点仍一共计 1，所以可给原负项作上盖。多出的 \(v<z\) 只会使 \(\log(mz)/\log X\) 的积分边界外移 \(O(1/L)\)，因为 \(y\asymp X\)、\(mz\le U_*\)。具体地，对整个固定权一致有
\[
 \operatorname{li}((y+h+2)/m)-\operatorname{li}((y+2)/m)
 =\frac{h}{m(1-\log m/L)L}(1+O(1/L)).
\]
这里 \(1-\log m/L\ge k/2\)。在指数变量里，固定权的截止 \(mz\le U_*\) 与原主项的 \(\log m/L+\log z/L\le1\) 有同一极限。用素数倒数和及固定分盒，新增的边界带在积分中趋于零。这段损失通过同一进程主项带上 \(1/\varphi(D)\)。短均值的最大值统一对固定权求取。

## 固定进程内的主项与逐项预算

令筛级 \(Q_s=X^\lambda/L^{C_1}\)。多对数范围内取 \(C_1>C+B_0+2\)。幂级范围内有 \(\lambda+\kappa\le\theta-1/2\)，取 \(C_1>C+2\) 可吸收 \(D\le2X^\kappa\) 的常数 2，端点亦成立。两种情况下 \(DQ_s\le Q\)。各筛截断至少 \(X^k\)，且充分大 \(X\) 时 \(D<X^k\)，所以筛时可预先删去所有 \(\ell\mid D\)。固定在一行 \(p\equiv r\bmod D\) 后，前向进程为
\[
 p\equiv r\bmod D,\quad p\equiv-2\bmod v.
\]
其中 \(v\) 含前向标签和筛除数，是与 \(2D\) 互素的平方自由数。换序进程为
\[
 mv_0\equiv r+2\bmod D,\quad mv_0\equiv2\bmod v,
\]
其中 \(v_0\) 是实际末素，\(v\) 仅是筛除数，平方自由且同时避开 \(2,D\)。相容性保证两种 CRT 的余类均约化。所有切换 \(m\) 同 \(D\) 互素，即使 \(D\) 有素数幂也成立。

设
\[
 \mathcal K(D)=\frac1{\varphi(D)}
        \prod_{\substack{\ell\mid D\\\ell>2}}
               \left(1-\frac1{\ell-1}\right)^{-1},
 \qquad \Xi_D(h)=2 C_2\, \frac{h}{L^2}\mathcal K(D).
\]
这是前向与反向共同的精确局部归一。进程质量除以 \(\varphi(D)\)，筛积为
\[
  \prod_{\substack{2<\ell<z\\\ell\nmid D}}
       \left(1-\frac1{\ell-1}\right)
  = (1+o(1))\frac{2C_2e^{-\gamma}}{\log z}
        \prod_{\substack{\ell\mid D\\\ell>2}}
          \left(1-\frac1{\ell-1}\right)^{-1}
\]
且 \(o(1)\) 在 \(z\ge X^k\) 上一致。由此
\[
 \frac{\mathcal K(D)}{D/\varphi(D)^2}
 =2^{-\mathbf1_{2\mid D}}
       \prod_{\substack{\ell\mid D\\\ell>2}}
       \left(1-\frac1{(\ell-1)^2}\right)^{-1}.
\]
右端介于两个绝对正界，所以 \(\Xi_D(h)\asymp hG(D)^2/(DL^2)\)。删去素数只会减小线性筛维数条件中有限乘积的比，原乘积常数可统一。所有主系数与先前 \(\lambda=0.4707\) 的有理区间证书相同，归一净量大于 \(0.001\)。第 5 项的下筛在对数级边界剪裁后仍有同一积分。[主系数和正下界](Chen39WuShortTargets.md#极限主项和正余量)

平方因子费用可先用未分进程的 \(O(X^{1-k})\)。它相对 \(\Xi_D(h)\) 为 \(O(DL^2X^{1-k}/H_0)=o(1)\)，因两段范围分别有 \(\theta_0>1-k\) 和 \(\theta-\kappa\ge\theta_0\)。换序中 \((m,v)>1\) 的真实行为空，由 \(mv_0\equiv2\bmod v\) 且 \(v\) 为奇数推出。若补成可用标准筛积的主项，任一共同素数 \(\ell\) 至少 \(X^k\)，固定 \(\ell\) 有 \(\sum_{m\ll X^{1-k},\,\ell\mid m}1/m\ll L/\ell\)。对平方自由 \(v\) 中含 \(\ell\) 的 \(\varphi(v)^{-1}\) 和用 \(O(L^{O(1)}/(\ell-1))\)。最后对 \(\ell\) 求和，费用为 \(O(h X^{-k}L^{O(1)}/\varphi(D))=o(\Xi_D(h))\)。线性筛误差参数先取固定小值，剩余 Mertens 和指数积分误差相对于 \(\Xi_D(h)\) 一致趋零。

## 重复倍数与例外集

把全部分布费用逐 \(D\) 上盖为
\[
 \mathcal R(D)=
 \sum_{\substack{v\le Q_s,\ \mu^2(v)=1\\ (v,D)=1}}
 (1+\omega(v)^2)\left(E_{f_0}(Dv)+\sum_{i\in\{7,8,9,10,13,14\}}E_{f_i}(Dv)\right).
\]
前向至多两枚标签，每个 \(v\) 的标签选择次数为 \(O(1+\omega(v)^2)\)。有限个线性筛系数有界。换序已把标签平均进 \(f_i\)，不再额外乘标签组合数。

固定总模 \(q=Dv\)，因 \((D,v)=1\)，只能把各完整素数幂分到两边。\(v\) 平方自由，所以指数至少 2 的素数幂必全进 \(D\)，其余至多 \(2^{\omega(q)}\) 种选择。重复出现的加权上界因此是
\[
 2^{\omega(q)}(1+\omega(q)^2)\ll3^{\omega(q)}.
\]
代入 (3)，对全部考虑的 \(D\) 有 \(\sum_D\mathcal R(D)\ll_A H_0/L^A\)。多对数范围取 \(A>B_0+4\)，则每个 \(D\) 上 \(\mathcal R(D)=o(\Xi_D(h))\)。幂级范围剔除
\[
\]
直接求和得 \(\sum_{D\in\mathcal E}1/D\ll_A L^{3-A}\)，在每个剩下的 \(D\) 上，分布费用至多 \(O(\Xi_D(h)/L)\)。位置、长度和约化类的最大值全在逐模误差内。与净系数合并，两种模数范围都可保留 \(0.0005\Xi_D(h)\)，从而得到 (1)。

## 接回已知真右端

若已核 \(q_0,q_0+6\) 都是真陈、\(q_0\equiv5\bmod6\)、\(q_0\le X/4\)，则冻结目标窗的任一子窗平移 \(-q_0\) 后，左端物理位置在 \([X,2X]\)。要计 \(n\equiv b\bmod D\)，取 \(r=b-q_0\bmod D\)，只需 \(\gcd(r(r+2),D)=1\)。左端粗糙度给 \(p\equiv5\bmod6\)，所以 \(n=p+q_0\equiv4\bmod6\)，并用同一个 \(p\) 表示 \(n+6\)。对适用模数、全部相容行与上面所述长度的目标子窗，得到同一个 (1) 尺度的不同真目标。预先指定的幂级模数仍须单独核验是否属于例外集。
