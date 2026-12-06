# 仅多对数级的真实右库存能覆盖多少原窗目标

Fix an admissible target row \(n_0\bmod1050\) in either hard case, with the genuine right wheel \(b\) and left wheel \(l=n_0-b\). For every sufficiently large \(X\) let \(S\subset I_q\) be any \(K\) actual, right-squarefree complete right witnesses in this wheel, with all factors of \(v=q+2\) above \(X^\kappa\) for a fixed \(\kappa>0\). This is a conditional premise about the actual desired right stock. If \(K>0\), the number of different original hard targets admitting a complete squarefree same-witness Chen representation is
\[
 \gg \frac{X}{(\log X)^2/K+(\log\log X)^2}. \tag{1}
\]
No AP or Fourier hypothesis on \(S\) is needed. Moreover there is an absolute integer \(B_0\) such that it suffices to have \(K\gg(\log X)^2\) and
\[
 \sum_{\substack{m\le(\log X)^{B_0}\\(m,1050)=1}}
 \max_{u\bmod m}\left||S\cap(u\bmod m)|-K\mu_m(u)\right|\ll K \tag{2}
\]
to obtain \(\gg X\) different actual targets. Here the four-root probability \(\mu_m\) is that of [the sparse AP theorem](SparseActualChenTransfer.md), and only squarefree \(m\) are needed. The right side of (2) has no required logarithmic saving. This conclusion is a positive proportion, weaker than a power-saving exceptional set.

For the true left set use \(A\subset(3X/4,11X/10]\), \(p=l\bmod1050\), with \(p\) true prime, \(p+2\) squarefree in \(P_2\), and \(P^-(p+2)>X^{.104}\). Its size is \(\gg X/\log^2 X\). One direct way to obtain this input is the same fixed-wheel one-colour Chen argument on \(p\in I_q\), with \(p+2\) the designated high colour and the left class \(l,l+2\) both units by hypothesis. It has exactly the pointwise half-mark and switched-triple debit of the local proof. Compared in their respective Euler units, dropping the two auxiliary colours increases the baseline and permits the same upper bounds on the half-mark and switched debits: the one-colour lower uses \(f(D/a)\) at the full depth, each former vector upper component adds nonnegative dimension and consumes level, and adding two colour sums to the Selberg denominator model can only reduce its truncation probability. The original .99559 lower and .78546, .17491 upper bounds therefore leave a positive fixed constant in the one-colour unit \((|I_q|/\phi(1050))\prod_{7<\ell\le X^{.104}}(1-1/(\ell-1))\gg X/\log X\) of log-weight. The two unit wheel residues on the original and switched sides suffice, and square factors of \(p+2\) above the high cutoff are negligible. Alternatively the following deduction holds for any true physical left stock with the stated size and power roughness. Every sum from \(A\) and \(S\) belongs to the original target window.

For the exact vector comparison, \(f_s\le1\le F_s\) and \(F_t\ge f_t\) imply \(f_tF_s^2-2F_tF_s(F_s-f_s)\le f_t(2F_s-F_s^2)\le f_t\le f(D/a)\). The one-dimensional prime cut can include all primes \(7<\ell\le X^a\) with the same fixed-wheel density; unlike the previous six-root fiber it has no additional moving low roots.

Write \(A_0=|A|\), and for \(q\ne q'\in S\) set \(d=q-q'\). This is a nonzero multiple of 1050, hence \(d\ne\pm2\). Left overlaps on the two shifts force four simultaneous power-rough forms \(p,p+2,p+d,p+d+2\). Ordinary upper sieving in the integer interval gives, uniformly in \(d\),
\[
 |A\cap(A+d)|\ll X(\log X)^{-4}J(d),\qquad
 J(d)=\prod_{\ell\mid d(d^2-4),\,\ell>7}\left(1+\frac{2}{\ell-4}\right).
\]
Indeed the four roots reduce to two when \(\ell\mid d\) and to three when \(\ell\mid d\pm2\). The indicated local ratio bounds both; the unexceptional sieve has dimension four. One may sieve only to a sufficiently small fixed power below .104, so standard counting errors on labels of total level \(<X^{1/2}\) are negligible. The combined integer \(D=|d(d^2-4)|\ll X^3\). Mertens for primes \(\le\log X\) and \(\sum_{\ell\mid D}\log\ell\ll\log X\) on the tail give \(J(d)\ll(\log\log X)^2\).

The additive energy is at most \(A_0K+O(XK^2(\log X)^{-4}(\log\log X)^2)\), while the pair count is \(A_0K\). Discarding square contamination removes \(o(A_0K)\) actual edges: for each fixed right \(q\), its at most five actual right prime factors are all \(\gg X^\kappa\) (shrink \(\kappa<1\) if needed), and each excludes \(O(X^{1-\kappa}+1)\) possible left integers. The forced 5 is absent from the left by its wheel. The remaining edge multiplicities have no larger second moment, so Cauchy–Schwarz proves (1).

For the positive-proportion improvement expand \(J(d)=\sum_{m\mid\operatorname{rad}(D)} j(m)\) with \(j(m)=\prod_{\ell\mid m}2/(\ell-4)\) on squarefree moduli coprime to 1050. Under the normalized product measure with weights \(j(m)/J(d)\), the expected \(\log m\) is
\[
 \sum_{\ell\mid D,\,\ell>7}\frac{2\log\ell}{\ell-2}
 \ll \log\log X .
\]
Split at \(\log X\); the below-split sum follows from prime Mertens, and the above-split sum is \(O(\log D/\log X)\). Markov with a sufficiently large **fixed** \(B_0\) retains at least half of the total \(J(d)\) on labels \(m\le(\log X)^{B_0}\). For a fixed \(q'\), divisibility \(m\mid (q-q')((q-q')^2-4)\) permits at most \(3^{\omega(m)}\) classes. Their model cost is at most \(K\prod_{\ell\mid m}3/(\ell-4)\). Multiplying by \(j(m)\) and summing gives \(O(K)\) by convergence of \(\prod_{\ell>7}(1+6/(\ell-4)^2)\). The total AP error in (2) also costs at most \(O(K)\), since \(j(m)3^{\omega(m)}=\prod_{\ell\mid m}6/(\ell-4)\le1\). This controls the average of \(J(d)\) over the right pairs by \(O(1)\), even though an individual pair may cost \((\log\log X)^2\). Cauchy–Schwarz then gives \(\gg X\) actual targets with the same squarefree cleanup. The hard target row and the active left and right wheels are fixed throughout.

## Sharpness of the nonuniform-inventory scale

At the natural right scale \(K\gg X/\log^4 X\), the positive-proportion implication needs **no independently hypothesized AP information**. The genuine right forms \(q,t,u\) are prime and \(v\) is power-rough, so all four are rough through a sufficiently small fixed \(X^\xi,\ \xi<\kappa\). In any permitted class mod \(d\le(\log X)^{B_0}\) of the already fixed wheel, four-root elementary upper sieving on the remaining integer progression gives
\[
 S(d,u)\ll_\xi \frac{X}{d(\log X)^4}
 \prod_{\ell\mid d}(1-4/\ell)^{-1}
 \ll K\mu_d(u).
\]
The class is empty when any right root is prohibited. Uniformity holds because all moduli here are fixed polylog powers and the interval for the residual parameter has length \(\asymp X/d\). The argument bounding the average singular factor needs only this one-sided class bound, since all expanded \(j(m)\) are nonnegative. Thus a lower bound of natural order on the genuine complete right inventory alone implies \(\gg X\) different true represented targets in the physical window. The lower bound on that inventory itself is still unavailable here.

This black-box conclusion cannot be promoted to density one from total size alone: at a fixed \(\ell>7\), a single right residue contains at least \(K/\ell\) actual points, still of natural order when the parent is. The target residue equal to that right residue modulo \(\ell\) then has \(p=n-q\) divisible by \(\ell\) for every retained right point, removing a fixed positive density of physical targets.

Starting from any genuine right carrier \(R\) of size \(K_0\gg X/\log^A X\), fix \(Y=\sqrt{\log X}\) and \(m=\prod_{7<\ell\le Y}\ell=X^{o(1)}\). By pigeonhole one residue \(a\bmod m\) contains \(K_0/m=X^{1-o(1)}\) or more of the actual right points, without any parent equidistribution hypothesis. Use only this physical subinventory. A genuine left \(p\) with \(p,p+2\) clean to a fixed power can occur only if \(n-a,n-a+2\) are both units at every \(\ell\mid m\). Counting these CRT classes in the original \(n\) interval gives at most
\[
 O\!\left((X+m)\prod_{7<\ell\le Y}(1-2/\ell)\right)
 =O(X/(\log\log X)^2)
\]
represented targets. This matches (1) in order for the power-rough true left set. Even when \(p+2\) need only be an unrestricted \(P_2\), at most one different \(\ell\le Y\) can divide it, since \(p+2\gg X>Y^2\). The CRT count increases by at most the multiplicative factor \(1+\sum_{\ell\mid m}1/(\ell-2)\ll1+\log\log Y\). Thus a genuine right set of near-full exponent can, by this actual thinning, represent only \(O(X\log\log\log X/(\log\log X)^2)=o(X)\) targets even with the unrestricted true Chen left side. For the full desired right carrier, its initial dense existence remains a conditional premise; the pigeonhole obstruction applies without that premise to every presently available dense genuine partial inventory.
