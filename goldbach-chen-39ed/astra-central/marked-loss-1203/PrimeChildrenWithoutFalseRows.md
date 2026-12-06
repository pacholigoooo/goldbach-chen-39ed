# 预定二幂后可以明确选出的真素细模

使用同一 [原真库与负半面宽带](NegativeHalfRefinement.md)。这里 \(P_n\) 是同一真陈左端、两条真实 \(P_2\) 伴随和两枚真中心的权量。阈值与模数的选取只用 \(X\)，不读取任何原目标的 \(P_n\) 或候选名单。

## 对所有目标精确的一类真素细因子

令 \(T\ge8\) 是**预先指定**的二幂，\(K=\sqrt X/T\)。对 \(K\) 充分大，存在绝对常数 \(c,c_1>0\)，令 \(y=c\log K\) 并取
\[
 U=\left\lfloor c_1\,y\,\frac{\log y\,\log_3 y}{\log_2 y}\right\rfloor,\quad
 R=2K/\sqrt U,\qquad P_{\rm odd}=\prod_{3\le\ell\le y,\ \ell\ {\rm 素}}\ell .
\]
其中 \(\log_j\) 为第 \(j\) 个迭代自然对数。可在模 \(P_{\rm odd}\) 选一条确定的单位类 \(c_T\)，使**每一枚**满足 \(R<h\le2R,\ h=c_T\bmod P_{\rm odd}\) 的素数都有
\[
                     K^-_{Th,n}=P_n
       \quad\hbox{对所有原 }n\hbox{ 及所有共同点权成立}.                 \tag{1}
\]
该类实际含 \(K^{1-c-o(1)}\) 枚以上的真素细因子。整数细因子也全都适用。从 \(Th\) 起的所有倍模仍精确。这给所指定的二幂以一个可复核的细模集合，普通的未选下一层不在此结论内。\(T\asymp\sqrt X/(\log X)^\kappa\) 时，\(h\) 只具有对数幂大小，并比自动空带的尺度 \(K\) 小一个趋于无穷的 \(\asymp\sqrt U\) 因子。\(T\) 固定时 \(Th\asymp\sqrt{X/U}\)，此时 \(U\asymp(\log X)(\log_2 X)\log_4 X/\log_3 X\)。

**物理余商。** 若实际负半面出现双合点，必有 \(r>s\)、\(r-s+6\) 为 \(Th\) 的正倍数。故 \(r>Th-6\)。写 \(a=1+Th\,u,\ u\ge1\)，由 \(ra=q<X\) 得
\[
                u<\frac{X}{Th(Th-6)}\le U
\]
于所选尺度成立。另一方面，\(a\) 的每枚素因子均 \(>X^\xi\)。因此只须给 \(M=Th\) 规定一条余类，使 \(1+Mu\) 在 \(1\le u\le U\) 中每一个都有一枚奇素因子 \(\le y\)。这只排双合假点。实带本身已经排掉一素一合，而真双素的两个商始终都是 1。

**将覆盖区间移到单位起点。** Ford、Green、Konyagin、Maynard、Tao 的 (1.2)–(1.3) 表明，在全素数原根积模 \(\prod_{\ell\le y}\ell\) 上，有长度 \(\gg y\log y\,\log_3y/\log_2y\) 的连续非单位区间。只取其中的奇数 \(z\)，并记 \(m=(z+P_{\rm odd})/2\)。这些 \(m\) 是连续整数，且各有奇素因子 \(\le y\)。在这个区间左方，取距离最近的、与 \(P_{\rm odd}\) 互素的整数 \(m_*\)。周期性保证其存在，\(m_*+1,\ldots,m_*+U\) 全非单位，取 \(c_1\) 充分小即可。选
\[
                   c_T=(T m_*)^{-1}\pmod {P_{\rm odd}}.
\]
于是 \(m_*(1+Th\,u)=m_*+u\bmod P_{\rm odd}\)，恰给所需的真素因子。可以在一个周期内取满足条件的最小非负单位 \(m_*\)，使选取规则唯一。整个覆盖不涉及 \(q\) 的分布。[Ford 等，《Long gaps between primes》，(1.2)–(1.3)](https://arxiv.org/pdf/1412.5029#page=4)

**真素细因子确有供给。** \(\log P_{\rm odd}=(c+o(1))\log K\)，而 \(\log R=(1+o(1))\log K\)。在 Thorner–Zaman 定理 1.1 取上端 \(x=2R\)、窗长 \(R\)、模 \(P_{\rm odd}\)。即使有实异常零，其主项调节 \(\lambda\) 也由西格尔界及中值式 (1.5) 得 \(\lambda\ge K^{-o(1)}\)。故 \(\lambda R/\varphi(P_{\rm odd})\ge K^{1-c-o(1)}\)。先固定 \(\epsilon=.01\)，再取 \(c<1-32/37-\epsilon\) 足够小。原论文的相对误差至多 \(C_\epsilon\exp(-c_\epsilon/(2c))<1/2\)，且主项满足定理的 \(x^{\theta+\epsilon}\) 下限。除以 \(\log(2R)\) 即得上述素数枚数，充分大起点容许无效。此处使用的是细因子 \(h\) 的真实素数进程；原 \(q,t,U,V,p\) 的通过量尚无相应下界。[Thorner–Zaman，定理 1.1 及 (1.2)、(1.5)](https://arxiv.org/pdf/2108.10878#page=2)

## 仅用初等覆盖的版本

若取 \(U=\lfloor c_2\log K\rfloor\)，不必寻找长间隔。令 \(P_{\rm odd}\) 包含到 \(2U+1\) 为止所有奇素，取 \(Th=2\bmod P_{\rm odd}\)。每个 \(1+Th\,u\) 都被 \(1+2u\) 的一枚奇素因子整除。这给所有 \(X,T\) 的明确公式，模数合取及上述真素进程的证明不变。若细因子只须为整数，则两种版本的 (1) 都只用覆盖和 CRT；在 \((R,2R]\) 的指定类中已有 \(\asymp R/P_{\rm odd}\) 个整数。

还有一列**纯二幂**本身可以逐个指定。给整数 \(U\ge2\)，令
\[
 C=\mathop{\rm lcm}_{3\le\ell\le2U+1,\ \ell\ {\rm 素}}(\ell-1),\quad
 k=1+C,\quad M=2^k,\quad X=\lfloor UM^2/4\rfloor .
\]
由于费马小定理，\(M=2\bmod\ell\) 对这些奇素全成立，故同样 \(K^-_{M,n}=P_n\) 逐目标精确。该断言沿已指定尺度成立。可取 \(U\) 趋于无穷，使
\[
                   M\ll\sqrt{\frac{X\log_4 X}{\log_2 X\,\log_3 X}}.
\]
为核对这一量级，写 \(x=2U+1\)。\(\log C\ll x\log_2x/\log x\)。在 \(\log C\) 中，底素不超过 \(x/\log x\) 的一次项共 \(O(x/\log x)\)，所有高次素幂共 \(O(\sqrt x\log^2x)\)。若底素 \(v>x/\log x\) 出现，则 \(mv+1\le x\) 为素且 \(m\le\log x\)。整数二根上筛给这部分的 \(\log v\) 总和至多
\[
 \ll\frac{x}{\log x}\sum_{m\le\log x}\frac{1}{m}\frac{m}{\varphi(m)}
 \ll\frac{x\log_2x}{\log x}.
\]
奇 \(m\) 在这里无解；偶 \(m\) 的局部奇异因子一致 \(\ll m/\varphi(m)\)，区间 \(x/m\gg x/\log x\)，可筛至固定幂。末一均值由展开 \(m/\varphi(m)=\sum_{d\mid m}\mu^2(d)/\varphi(d)\) 得出。因此 \(U\gg(\log k)\log_2 k/\log_3 k\)。又 \(k\ge U\) 对大 \(U\) 成立，由 \((U,2U]\) 中一枚素数即知；故 \(k\asymp\log X\)，代入得上式。

所有精确门都允许把原 \(C_m^\flat\) 在宽带内的扣项仅保留于所选负半面，宽带外仍按原账接收全部单素入射。选到 (1) 中任一细因子后，对任意原小模的两正项有 \(A_m+B_m-C_{m,Th}^{\rm new}=P_n\)。这个等式允许只证明一份非负通过量为正；覆盖和真素细因子的数量本身没有给出其正性。
