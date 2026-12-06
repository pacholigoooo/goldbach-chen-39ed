# 真库存切片同时仿全套亚幂模统计，并漏掉 \(X^{1-o(1)}\) 个目标

Let \(R_X\subset I_q\) be **any actual integer inventory** on a fixed original right wheel \(b\bmod1050\), with \(K=|R_X|\gg X/\log^A X\). It may consist of true primes, genuine Chen right endpoints, or any available partial or complete right tuples. Set \(M=\exp(\sqrt{\log X})\), \(D=\lfloor M^{1/4}\rfloor\). For each fixed \(H\ge0\), one can choose an actual prime \(m\in(M,2M]\) and \(a\bmod m\) such that \(S_X=R_X\cap(a\bmod m)\) has cardinality \(K_S=(1+o(1))K/m=X^{1-o(1)}\) and
\[
 \sum_{d\le D}\tau(d)^H\max_{u\bmod d}
 \left||S_X\cap(u\bmod d)|-\frac1m|R_X\cap(u\bmod d)|\right|
 \ll \frac Km M^{-1/4+o(1)} .
\]
Thus the subinventory inherits any small-modulus AP theorem of its parent, up to these relative errors. No distribution assumption on \(R_X\), even at fixed moduli, is needed for this comparison. The identical bound also holds with exact normalization \(K_S/K\) on the full stated range.

Every physical target \(n=a\bmod m\) has \(p=n-q\) divisible by \(m\) for every \(q\in S_X\). As \(p\gg X>m\), none of these left integers is prime. Intersecting with the admissible target wheel leaves \(\asymp X/m=X^{1-o(1)}\) original hard targets. All right predicates of \(R_X\) survive in \(S_X\). For a complete genuine right stock \(R_X\) the initial dense stock is itself conditional; the subgroup comparison and loss of prime left endpoints are unconditional for every supplied dense stock, including today's actual partial stocks.

To prove the comparison, for any complex weights \(w\) supported in the physical interval, complete in the single prime modulus and apply the ordinary additive large sieve to the reduced, distinct fractions \(j/m\):
\[
 \sum_{M<m\le2M,\ m\ {\rm prime}}\sum_{a\bmod m}
 \left|\sum_{q=a(m)}w(q)-m^{-1}\sum_qw(q)\right|^2
 =\sum_m\frac1m\sum_{j=1}^{m-1}|\widehat w(j/m)|^2
 \ll\frac{X+4M^2}{M}\sum_q|w(q)|^2 .
\]
For \(w=1_{R_X}1_{q=u(d)}\), summed over all \(u\) and \(d\le D\), the norm-square sum is \(KD\). Include also \(\sqrt D\,1_{R_X}\) and all centered functions \(w'=1_{R_X}(1_{q=u(d)}-|R_X\cap(u\bmod d)|/K)\). For the latter the norm-square sum over \(u\) is at most \(K\) per \(d\), while their sums on the sliced class are exactly \(S_X(d,u)-(K_S/K)R_X(d,u)\). Total norm-square for all tests is at most \(3KD\). There are \(\gg M^2/\log M\) prime/residue pairs. At some such pair the sum of squares of all resulting AP errors is \(\ll XKD\log M/M^3\). Cauchy–Schwarz in \(d\) and \(\sum_{d\le D}\tau(d)^{2H}=D^{1+o(1)}\) give the advertised bound with either normalization. The amplified constant test gives \(|K_S-K/m|\ll (K/m)M^{-1/2+o(1)}\).

The errors beat every inverse power of \(\log X\). More generally any prescribed subpower level \(D(X)=X^{o(1)}\) can be disguised by choosing \(M=X^{o(1)}\) sufficiently large compared with \(D(X)^4(\log X)^{O_A(1)}\).

This construction distinguishes a sparse power-exception transfer from the [positive-proportion statement from mere polylogarithmic moduli](PolylogInventoryManyTargets.md). Even perfect-looking true AP data at all subpower moduli up to a prescribed level and a near-full exponent for \(K_S\) may leave a much larger modulus (still subpower) on which every physical left candidate is composite. The positive-power AP range in [the true-left sparse transfer](SparseActualChenTransfer.md), or comparable nonzero-frequency information, detects this particular construction.

## Rescaling each tested AP moves the comparison close to the hidden modulus

There is a stronger version with any \(D<M\). For the uncentered \(w_{d,u}\), write \(q=u+d j\) on its support. This has length \(O(X/d+1)\) in \(j\), and since \(m>D\) is prime, \(q=a\bmod m\) is a single class \(j=(a-u)/d\bmod m\). The large sieve in the \(j\) variable therefore costs \(O((X/d+M^2)/M)\|w_{d,u}\|_2^2\). Summing first in \(u\) and then \(d\) costs
\[
 \ll \frac{K}{M}\left(X\log(2D)+M^2D\right).
\]
To keep the exact normalization put \(p_{d,u}=R_X(d,u)/K\). Then \(L=\sum_{d,u}p_{d,u}^2\le\sum_d\max_u p_{d,u}\ll (X/K)\log(2D)+D/K\), because a single AP contains \(O(X/d+1)\) integers. Include the one additional constant test \(\sqrt{\max(1,L)}\,1_{R_X}\) with its length-\(X\) large-sieve bound. The centered error \(\Delta_{d,u}-p_{d,u}\Delta_0\), where \(\Delta_0=K_S-K/m\), is controlled in sum of squares by twice the resulting combined budget. One may also add \(\sqrt{\log(2D)}\,1_{R_X}\) to guarantee a particularly accurate estimate of \(K_S\) without affecting the scale. Averaging over all \((m,a)\), then using Cauchy–Schwarz and \(K\gg X/\log^A X\), gives relative weighted discrepancy in either normalization at most
\[
 D^{o(1)}(\log X)^{O_{A,H}(1)}
 \left[\sqrt{\frac{D X}{K M}}+D\sqrt{\frac{M}{K}}\right].
\]
For \(M=\exp(\sqrt{\log X})\) and \(D=M^{1-\epsilon}\) this is \(M^{-\epsilon/2+o(1)}\). Hence the entire subpower AP comparison is valid nearly up to the hidden obstructing modulus itself. With \(M=X^\zeta,\ D=X^\lambda\), it gives power-relative precision whenever \(0<\lambda<\zeta\), \(2\lambda+\zeta<1\) and one takes \(\zeta<1/2\) for the constant-test estimate. The retained real stock has \(K_S=X^{1-\zeta+o(1)}\) and still misses \(\asymp X^{1-\zeta}\) hard targets, excluding exceptional exponents greater than \(\zeta\) for any argument based only on such low-mode summaries of that stock.
