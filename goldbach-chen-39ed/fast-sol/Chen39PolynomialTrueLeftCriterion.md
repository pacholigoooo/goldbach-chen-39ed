# 幂次稀疏右库的真陈左端转移

固定 \(C,A,B\ge1\)，这些常数先于原陈筛的横秩 \(Q\) 选定。存在 \(t>\epsilon>0,\rho>0,c>0,\gamma>0\)，使得以下对每个充分大的 \(X\) 成立。记 \(T=X^t\)，任意预选 \(F\subset[0,2X]\)。把 \(p=n-q>0\) 分为互不相交的二倍区间 \((N,2N]\)，将 \(q,n\) 各按一个固定小轮分组。一个块内的记号为
\[
 G(p)=p(p+2),\qquad A_z(p)=\mathbf1_{\forall\,\ell\le z,\ \ell\ {\rm prime},\,\ell\nmid G(p)},\qquad
 K=\sum_{q\in F_a}J_N(n-q)A_T(n-q).
\]
\(J_N=\mathbf1_{(N,2N]}\)，\(F_a\) 是预置右库的固定右轮类。只用使 \(p,p+2\) 避开轮素数的目标与右轮配对。令 \(R(z)=(1+\log T)/(1+\log z)\)，取固定 \(z_*\ge 11,2B\)，小轮含全部 \(\ell\le z_*\)。令 \(z_i=\max(z_*,T^{2^{-i}})\)，于首次达到 \(z_*\) 处停止。

**单一非负检查。** 对每个要转移的块，只需核验 \(\mathcal E_n\le\eta K\)，其中
\[
 \mathcal E_n=\sum_{q\in F_a}J_N(p) E(p)D_{(z_*,T]}(p).
 \tag{1}
\]
\(\eta>0\) 是固定小常数。下文给出由低素数命中数形成的非负缺额 \(E(p)\) 及正短除数和 \(D\) 的确切定义。二者只用 \(\ell\le T\) 的素因子和素赋值。一个可逐进程查验的充分条件如下。

**短进程条件。** 对每个块的下截断 \(z=z_{i+1}\)，及每个 \(d\le X^{1/16}\) 且所有素因子均在 \((z,T]\) 的整数 \(d\)，要求
\[
  N_n(z;d):=\sum_{q\in F_a}J_N(p) A_z(p)\mathbf1_{d\mid G(p)}
     \ \le\ C K\,R(z)^A\,\frac{B^{\omega(d)}}{d}.
 \tag{P}
\]
允许 \(d=1\) 和素数幂。这里左整数只测试小素数和整除，没有任何左端素性或陈性筛。也可以逐个 \(d\) 对至多 \(2^{\omega(d)}\) 个约定根分别给进程上限，此时将该因子并入 \(B^{\omega(d)}\)。

对同一份 \(F\)，除 \(O(X^{1-\rho})\) 个原目标外，只要 \(K_n(T)\ge X^{1-\epsilon}\)，且该目标的每个 \(N\ge X^{1-2\epsilon}/2,\ K\ge X^{1-2\epsilon}\) 的相容块满足 (1) 的上限，就有至少 \(c K_n(T)\) 个不同 \(q\in F,\ q\le n\) 使 \(p=n-q\) 为真陈素数，且 \(p,p+2\) 均无 \(\le X^\gamma\) 的素因子。\(K_n(T)\) 计原物理范围内全部通过 \(T\) 的 \(q\)。亦可只把满足该上限的大块纳入 \(K_n\)，只需保留的 \(K\) 之和达到门槛。例外集对这一份预置 \(F\) 一次选定，同一例外集适用于目标后来挑出的任意块。取 \(F\) 为实际双陈右端库时，输入仍为同一真实 \(q,q+6\) 库上的正量。本稿是解析充分条件。[原次指数转移](../Chen39SubexponentialTrueLeft.md) · [项目原点态陈权和显式 Fourier 界](../../tools/QuantRowsToJoint39ExplicitFourier.lean#L98)

## 低乘权与非负截断损失

第 \(i\) 块 \((z_{i+1},z_i]\) 的命中素数数为 \(h_i\)。定偶阶 \(m_i=2(r+i)\)，取
\[
 U_i=\sum_{j=0}^{m_i}(-1)^j\binom{h_i}{j},\quad E_i=\binom{h_i}{m_i+1},\quad
 P=\prod_i U_i,\quad E=\sum_i E_i\prod_{j\ne i}U_j.
\]
因为轮上已过 \(z_*\)，有 \(0\le P-A_T\le E\)，且 \(P=1\) 于 \(A_T=1\)。每个 \(U_i\) 在 \(h_i=0\) 时为 1，在 \(1\le h_i\le m_i\) 时为 0，否则等于 \(\binom{h_i-1}{m_i}\le E_i\)。展 \(P,E\) 的模至多 \(T^{b_0}\)，其中 \(b_0=4r+6\)。\(P\) 的平方自由模系数绝对值至多 1，\(E\) 的至多一个固定次除数权。对 \(E\) 选最下方命中块 \(i\)。其下必全数空，\(E_j=0\) 对 \(j>i\)。对上面每块用正系数多项式 
\(B_j^+=\sum_{u=0}^{m_j+1}\binom{h_j}{u}\)；当缺额放在 \(j<i\) 时，以 \(U_i\le E_i\) 盖住最低命中。于是
\[
 E(p)\le\sum_i (i+1) A_{z_{i+1}}(p) E_i(p)\prod_{j<i} B_j^+(p).
 \tag{2}
\]
右式每项是非负短进程测试，乘 \(A_z\) 所保留的素因子都在 \(z\) 以上。

在每一项应用 (P)，相当于以独立变量 \(v_\ell\) 的模型上盖，\(\mathbb P(v_\ell\ge a)=B/\ell^a\) 于 \(a\ge1,\ell>z\)，再乘 \(C K R(z)^A\)。该函数确为分布，因为 \(\ell>z_*\)。任何正系数整除式都可作这一比较，交叠的标记取最小公倍数。每块的模型 \(\mu_i=\sum_{\ell\ {\rm in\ block}\ i}B/\ell\) 一致有界，而 \(R(z_{i+1})\ll 2^{i+1}\)。原来被取成绝对值的上面各块，各费至多 \(\mathbb E2^{h_j}\ll_B1\)。活跃块有 \(\mathbb E E_i\le\mu_i^{m_i+1}/(m_i+1)!\)。因此先定任意常数 \(\eta>0\)，可固定 \(r=r(C,A,B,\eta)\) 使
\[
 \sum_{q\in F_a}J_N(p)E(p)\le\eta K,\qquad
 K\le\sum_{q\in F_a}J_N(p)P(p)\le(1+\eta)K.                         \tag{3}
\]
模级随块端指数几何下降。用同一上权在整个整数区间取绝对尾差只能给 \(X\) 乘一个固定阶乘损失及筛密度，高块的那个固定阶乘不随 \(X\) 递减。式 (2) 将损失归到实际纤维 \(K\)。

## 用短除数和得到固定容差

令 \(D_{(u,v]}(p)\) 为
\[
\sum_{\substack{d\mid G(p),\ d\le X^{1/32}\\
                  \ell\mid d\Rightarrow u<\ell\le v}}\tau(d)^{D_*},
 \tag{4}
\]
这里可取 \(D_*=772\)。若只取 \(G(p)\) 中指定素数范围的部分 \(g\)，则 \(\tau(g)^4\le 2^{768}D_{(u,v]}(p)\)。证法将大于 \(X^{1/64}\) 的素因子带重数抽出，因 \(G(p)\le X^3\)，至多 192 枚。其余带重数分组，各组积 \(\le X^{1/32}\)，每个已封闭组的积 \(>X^{1/64}\)，至多 193 组。由 \(\tau\) 的次乘性，取 \(\tau\) 最大的组即可。这样可直接处理低素数幂和小平方。

在 (2) 的第 \(i\) 项乘 \(D_{(z_*,T]}\) 时，由 \(A_{z_{i+1}}=1\) 可将短除数和限制为 \(D_{(z_{i+1},T]}\)。每个实际正系数项的合模至多 \(X^{1/32}T^{b_0}<X^{1/16}\)，故可用同一个 (P) 转入产品模型。再用 Cauchy–Schwarz，短除数和的平方由
\[
 \left(\prod_{z_{i+1}<\ell\le T}\sum_{j\le v_\ell}(j+1)^{D_*}\right)^2
\]
上盖。每枚素数的局部平方均值为 \(1+O_{B,D_*}(1/\ell)\)，由 Mertens 得总均值 \(\ll R(z_{i+1})^{D_1}\)。另一方面，上面各块有 \(\mathbb E(B_j^+)^2\le\mathbb E4^{h_j}=O_B(1)\)。活跃块满足
\[
 \mathbb E E_i^2
 \le \mathbb E[4^{h_i}\mathbf1_{h_i\ge m_i+1}]
 \le e^{3\mu_i}(4\mu_i)^{m_i+1}/(m_i+1)! .
\]
最后不等式以 \(\binom{h_i}{m_i+1}\) 盖住指示，再标出其中 \(m_i+1\) 枚素数。将阶乘尾的平方根、\(R(z_{i+1})^{A+D_1/2}\) 和各上块的常数损耗相乘。所得级数的和随 \(r\to\infty\) 趋零，故固定足够大的 \(r=r(C,A,B,\eta)\) 即给 \(\mathcal E_n\le\eta K\)。由于 \(D\ge1\)，(3) 随之成立。也可将 (1) 中的短和换成更大的 \(\tau(G_{\le T})^{D_*+1}\)，其中 \(G_{\le T}\) 含全量的低素数幂。这两种检查共用同一固定容差。

## 高素坐标投影允许低素幂

取任一固定左权 \(f(p)=\sum_{d\mid G(p),\, d\le \sqrt X}\lambda_d\)，\(|\lambda_d|\le A_1^{\omega(d)}\tau(d)^{A_2}\)，且 \(d\) 的素因子都 \(>z_*\)。系数和支撑可随 \(X,N\) 及选定筛端点变，常数 \(A_1,A_2\) 固定。在模 \(\ell^a\) 上 \(G(p)\) 只有 \(0,-2\) 两根。约分到 \(j/r\) 后，系数为 \(b_r s_r(j)\)，其中 \(s_r\) 是模 \(r\) 的两根 CRT Fourier 和，而
\[
 \qquad
 |b_r|\ll \frac{A_3^{\omega(r)}\tau(r)^{A_2}}{r}\,L^{A_4},\quad L=\log X.
\]
这是把同一素数的提升根精确地约回原来的两个根。移去约化分母有 \(>T\) 素因子的部分，等价于在每个模 \(\ell^a,\ell>T\) 上换成均值 \(2/\ell^a\)，保留低素幂本身。

格拉姆量在差 \(h\) 的局部因子是 \(2c_{\ell^a}(h)+c_{\ell^a}(h-2)+c_{\ell^a}(h+2)\)，\(c_{\ell^a}\) 为 Ramanujan 和。素幂 \(a\ge2\) 全部在平方系数权下给 \(O_{A_1,A_2}(\ell^{-2})\)，用 \(|c_{\ell^a}|\le\ell^a\) 即可。一次幂在 \(\ell\nmid h(h-2)(h+2)\) 时给 \(O(\ell^{-2})\)，命中时给 \(O(\ell^{-1})\)。标一枚 \(>T\) 的素数后，差 \(h\ne0,\pm2\) 的核至多 \(L^{O(1)}/T\)，三个对角差至多 \(L^{O(1)}\)。

项目旧物理窗法照用。将 \(J_N\) 在整数周期 \(M\asymp X,\ M>8X+20\) 展开，频率绝对和 \(O(L)\)。对同一个异常集先取相位，随后每个窗频率只调制预选右权与目标相位。约化分母 \(\le\sqrt X\) 的频率间距 \(\ge1/X\)。加法大筛及上面的核因此给
\[
 (|E_{\rm bad}|\Theta)^2
  \ll X|F_a| L^{C_2}\bigl(|E_{\rm bad}|+|E_{\rm bad}|^2/T\bigr).
 \tag{6}
\]
取 \(\Theta=X^{1-3\epsilon},\ t>6\epsilon\)。高投影的异常目标数是 \(O(X^{6\epsilon}L^{C_2})\)，和 \(N,n\) 的相对窗位置无关。若额外有 \(|F_a|\le X^{1-a}\) 且用 \(\Theta=X^{1-\varepsilon-s}\)，吸收条件可放宽为 \(t>2(\varepsilon+s)-a\)，例外界为 \(O(X^{2(\varepsilon+s)-a+o(1)})\)。[Montgomery–Vaughan 加法大筛](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf) · [旧平方自由投影与物理窗](../Chen39SubexponentialTrueLeft.md#全右窗只需更小的预筛)

## 由粗供给支付原陈权

令 \(\alpha=Q^{-3}\)、\(\sigma=\alpha/2^{28}\)，\(w=\lfloor(3N)^{2\alpha}\rfloor\)，\(\mathcal V_y=\prod_{T<\ell\le y}(1-2/\ell)\)（\(y\ge T\)）。对 \((T,y]\) 用固定初始深度的分块上下筛 \(L_y^{\rm hi},U_y^{\rm hi}\)，产品模型分别 \(\ge c_{\rm hi}\mathcal V_y\)、\(\le C_{\rm hi}\mathcal V_y\)，常数在 \(Q,N\) 之前固定。由逐点比较 \(A_w\ge P L_w^{\rm hi}-E U_w^{\rm hi}\)，结合 (3)、(6) 与 \(\eta<c_{\rm hi}/(4 C_{\rm hi})\)，得
\[
                  \sum_{q\in F_a}J_N(p)A_w(p)\gg \mathcal V_w K .
 \tag{7}
\]

写 \(W(p)=\tau(p)^4\tau(p+2)^4\)。原点态 \(\nu\ge m+U-v\) 的非负筛费要支付各原秩端点 \(y\le w\) 的 \(\sum J_N P A_y W\)。相容轮上 \(\gcd(p,p+2)=1\)，故可按 \(G(p)\) 的素因子分解 \(W\)。若 \(y\ge T\)，用 \(P U_y^{\rm hi}D_{(y,\infty)}\) 上盖。高部 \((T,y]\) 与 \(d\) 的素因子不交，投影的模型上限为 \(\mathcal V_y O(((1+L)/(1+\log y))^{D_2})\)。低部分只用 (3)。若 \(y<T\)，由 \(P\le A_T+E\) 分成硬低筛通过的部分和低缺额。前者的低素数除数权等于 1。由 (4) 得非负上盖
\[
 P A_y W \ \ll\ \bigl(P+E\,D_{(z_*,T]}\bigr)\,D_{(T,\infty)}.
\]
两组因子在 \(T\) 两侧分离。高投影给 \(O(((1+L)/(1+\log T))^{D_2})\)，低部只用同一个 \(\mathcal E_n\) 和 (3)。因此这里付的是 \(K\) 乘 \(1/t\) 的固定次幂。两种情形的原始多项式模数至多 \(X^{t b_0+1/16}w^{C_3}<\sqrt X\)，系数仍有固定次除数权，适用 (6)。由于 \(\mathcal V_y/\mathcal V_w\ll ((1+L)/(1+\log y))^2\) 于 \(y\ge T\)，而 \(\mathcal V_w((1+L)/(1+\log T))^2\asymp \alpha^{-2}\) 于 \(y<T\)，统一得到
\[
 \sum_{q\in F_a} J_N P A_y W
  \ll \mathcal V_w K\left(\frac{1+L}{1+\log(1+y)}\right)^{D_3}.
 \tag{8}
\]
这里 \(\mathcal V_w\asymp (t/\alpha)^2\)。上述比较对小 \(t\) 的常数一致。短除数和直接包含素数幂。原 \(v\) 的另一笔大平方费仍至多 \(X^{1-1/16+o(1)}L\)，因为 \(P(p)\le\tau(G(p))=X^{o(1)}\) 逐点成立。式 (7)、(8) 的投影加性误差 \(O(\Theta)\) 相对于保留块的 \(K\ge X^{1-2\epsilon}\) 为低阶。

先用 (8) 的固定 \(D_3\) 选原底秩 \(b>D_3+3\)，再选横秩 \(Q\) 足够大。原末个命中块包络把上费控制为
\[
 C_Q^3 L\mathcal V_w K\,O\!\left(\alpha^{-D_3}(\delta_Q+18\,2^{-Q})\right)
                    +O(X^{1-1/16+o(1)}L).
\]
\(C_Q=Q^{O(1)}\)，\(\delta_Q\) 比每个固定负次幂小，故该费用小于 (7) 的正模型量的四分之一。注意 (7) 的模型点每个至少 \(c_0\alpha^2\log(3N)\)。这一比较没有使用只对“双侧粗”的求和定理，直接使用其原逐点包络。[末块逐点与秩和](../../tools/QuantRowsToJoint39Debit.lean#L49) · [固定秩误差依赖](../../tools/Chen39CofactorRankDebit.lean)

## 乘权 Fourier 与全右窗

可具体取 \(t=\sigma/(16 b_0),\ \epsilon=t/32\)，故 \(t/\alpha\) 确为固定值，\(t>6\epsilon\)。低乘权 \(P\) 的支撑指数 \(\lambda=t b_0=\sigma/16\)。每个 \(d\) 的 CRT 根指示 Fourier 绝对和至多 \(2^{\omega(d)}\)，从而
\[
 \|\widehat{P U}\|_\infty
 \ll N^{1-\sigma}\sum_{d\le X^\lambda}2^{\omega(d)}
 \ll X^{1-\sigma+\lambda} L.
\]
项目已有类似的 \(\texttt{ranked_block_auxiliary_fourier}\) 乘权接口。本处直接用二根模展开。Parseval 在 \(\Theta=X^{1-3\epsilon}\) 给 \(\ll X^{1-2\sigma+2\lambda+6\epsilon}L^2\) 个异常目标，即幂次小量。一般若 \(|F_a|\le X^{1-a}\)，阈值 \(X^{1-\varepsilon-s}\)，则指数为 \(1-a-2\sigma+2\lambda+2(\varepsilon+s)\)。所以即使完整 \(F\) 未知是否稀疏，Fourier 项也可支付固定正幂门槛。[已核验的相近乘权接口](../../tools/QuantRowsToJoint39ExplicitFourier.lean#L232)

逐点乘 \(P\) 后，\(\nu,m\) 的支撑均通过 \(w>T\)，所以 \(P\nu=\nu,\ Pm=m\)。将误差与 \(F_a\) 卷积，扣去上述两个费用，除以 \(\log(3N)\)，留下 \(\gg\alpha^2\mathcal V_wK\asymp t^2K\) 个同点真陈左端。原秩固定后这是 \(\gg K\)。

先删 \(p<X^{1-2\epsilon}\)，每目标只少 \(O(X^{1-2\epsilon})\) 个候选。余下的二倍块中 \(X^{1-2\epsilon}/2\le N\ll X\)，故 \(w\ge X^\alpha\)，所有原筛估计最终一致。小 \(K\) 的块及有限轮合计只少 \(O(LX^{1-2\epsilon})\)。每块原秩端点 \(O(1+\log L)\)，将所有权、大筛及 Fourier 异常在这些确定的块和轮上取并，可取例如 \(\rho=\sigma/4\)。不同块及右轮计到不同 \(q\)。这给整个原窗的声明，并允许 \(\gamma=\alpha\)。

## 非循环的适用范围及差异

队长的另一份检查在 (1) 中使用原低除数矩 \(\tau(G_{\le T})^4\)，给容差 \(\eta_Q\le e^{-C_5/t}\)。那份检查也可闭合：逐点有 \(\tau(G_{>T})^4\le 16^{\Omega(G_{>T})}\le e^{C_5/t}\)，因为 \(G\ll X^2\)。通过 \(T\) 的干净部分仍可应用原高投影。把 \(y<T\) 的两笔费都乘入 (8) 时，以 \(\mathcal V_w((1+L)/(1+\log T))^2\asymp\alpha^{-2}\) 吸收 \(t\) 的额外缩小，故可先定 \(Q\)，再增低阶 \(r\)。独立 CRT 模型里，每块以低除数权重新加权，单素未标均值 \(1+O(1/\ell)\)，标记均值 \(O(1/\ell)\)，并且单块存活概率有固定正下界。因此该版的缺额相对真低筛至多 \(e^{-c r\log r}\)，取 \(\log r>C/\sigma\) 即能支付 \(e^{-C_5/t}\)。用本页短除数和 (1) 的版本，检查权不同，高除数矩由投影承担，\(\eta\) 可取固定小常数。两个判据都直接检查原整数上的正余量。

例如将 \(F_a\) 放在一个物理窗内的完整进程 \(q\equiv a_0\bmod d_0\) 的任意子集中，\(d_0\le X^{\epsilon/2}\) 且只含轮素数。若在相容块有 \(K\gg X/(d_0(1+\log T)^2)\)，(P) 自动成立。证明按 \(d\mid G(p)\) 分至多 \(2^{\omega(d)}\) 个类，步长恰为 \({\rm lcm}(d_0,W_*)d\)，这里 \(W_*\) 是固定小轮。\(d\) 的素因子均 \(>z\)，保留 \(A_z\) 所需的轮外两根不变。基本筛上界为 \(O(X2^{\omega(d)}/(d_0 d(1+\log z)^2))\)，模级和取整费可取 \(T^{C_4}\) 并由 \(d\le X^{1/16}\)、充分小的 \(t\) 吸收。完整进程并在物理块占固定比例长时，同一二根下筛也给这个 \(K\) 下界，此时它超过 \(X^{1-\epsilon}\)。对真正的预选右子库，只需验证其正阈值和短进程上限，两个陈右条件保持原样。有限个互不相交的预置右层，在各层的 (P) 常数相同时，可以先将同一块的 \(N_n(z;d)\) 和 \(K\) 分别相加，再对并库一次做 Fourier；该条件线性且不需要右层之间独立。[维数筛基本引理](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/en/acta-arithmetica/all/36/2/102606/rosser-s-sieve)

原 \(\texttt{Chen39SubexponentialTrueLeft.md}\) 的绝对截断能处理任意库的 \(Xe^{-c\sqrt{L\log L}}\) 门槛。本稿用条件 (P) 将这笔开支改按实际纤维，得 \(X^{1-\epsilon}\) 的充分准则。已有 \(\texttt{Chen39PolynomialMatchedRows.lean}\) 控制可匹配的整数轮类与重数，\(\texttt{Chen39SparseRightFamilies.md}\) 给总体真实命中或分配，都未给这条逐目标稀疏转移。对真实右库现有的短进程容量上界以整行长度和 \(J^6/L^4\) 为尺度；当库存只有 \(X^{1-\epsilon}\) 时，不能仅由这个绝对容量推出 (P) 的相对尺度。缺的是低层实际进程上限及正供给，而原陈 Fourier 的幂次节省已足够。[绝对真右容量](Chen39CriticalPresieve.md#真实双陈右库的进程容量) · [轮类匹配](../Chen39PolynomialMatchedRows.lean) · [稀右库的总体命中](../Chen39SparseRightFamilies.md)
