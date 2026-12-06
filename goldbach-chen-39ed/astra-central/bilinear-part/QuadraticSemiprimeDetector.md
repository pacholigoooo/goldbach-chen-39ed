# 中心实半素列在非负二阶 von Mangoldt 矩中的严格上费

沿用 [指定 v 的母列](DoubleCompositeMother.md) 的困难行、物理窗、模 \(1050\)、两左低粗、右全积平方自由和同一 \(M_n\) 单位。令 \(B_n\) 是该母列的所有真正 \(q\) 且 \(v\in P_2\) 的点，去掉双合数和标记要求。写
\[
 x(m)=\frac{(\mu*\log^2)(m)}{\log^2 m},\qquad
 {\cal U}_P(n)=\sum_{q\in B_n}(\log q)\,P(x(t))^2P(x(u))^2,\qquad
 N(n)=\sum_{q\in B_n,\ t,u\ {\rm prime}}\log q .
\]
Here \(\log^2\) is the arithmetic function \(d\mapsto(\log d)^2\). Squarefreeness gives \(x=1\) at primes, \(x=2\log r\log s/\log^2 m\in(0,1/2]\) at \(m=rs\), and \(x=0\) at integers with at least three prime factors. This last identity is the finite difference of a quadratic.

Fix a polynomial \(P(0)=0,P(1)=1,\ \max_{[0,1/2]}|P|\le1\). For each such fixed polynomial and all sufficiently small fixed \(\kappa>0\),
\[
 0\ \le\ {\cal U}_P(n)-N(n)\
 \le .097 M_n\int_0^{1/2}\frac{P(y)^2}{y\sqrt{1-2y}}\,dy
\]
uniformly for each hard target and all sufficiently large \(X\). In particular this is an unconditional bound on the entire actual false-component fee, including the center. A lower bound for the positive observable \({\cal U}_P\) exceeding the stated bound by a fixed positive multiple of \(M_n\) is sufficient. Such a lower bound remains open.

Indeed, any nonzero false point has \(m=t\) or \(u\) an actual semiprime. In the \(t\)-case switch to \(m=rs,\ r<s\) subject to the original window translated by 6 and the fixed wheel \(b_n+6\bmod1050\). The right prime condition is \(rs-6\) prime. Upper bound it by \(rs-6\) rough up to \(X^{.070}\), keep \(v\) rough to \(X^{.104}\), \(u\) rough to \(X^{.001}\), and keep both left low roots. Dropping the upper factor count on \(v\) and replacing \(P(x(u))^2\) by 1 can only enlarge the sum. For the \(u\)-case use \(m=rs=(q+8)/5\), \(q=5rs-8,\ v=5rs-6,\ t=5rs-2\). The residue is \((b_n+8)/5\bmod210\), a unit, and \((|I_q|/5)/\phi(210)=|I_q|/\phi(1050)\). For primes \(>7\), translating or multiplying by 5 is bijective on the full set of residues. In each switch there is one prearranged zero root and the same five reduced low roots counted with actual collisions. The three switched high roots are distinct nonzero; their joint density divided by the original one tends to \(.001/.070\). The actual divisors \(r,s>X^{.001}\) permit ordinary semiprime BV with any fixed exponent below one half, as in [the original switched band](../../../tools/Chen39PrimeQSemiprimeBand.md).

The high Selberg upper sieve takes total level .498. Under the full denominator measure the expected \(\log_X d\) is at most \(.070+.104+.001+o(1)\). Markov at radius .249 leaves mass at least \(1-.175/.249+o(1)\). The low sieve takes level .00005 and has relative error arbitrarily small with \(\kappa\). Thus the sum of the two prefactors, excluding the common integral, is bounded strictly by \(.097\), since
\[
 2\,\frac{.001/.070}{1-.175/.249} = .096138996\ldots < .097 .
\]
The semiprime shape measure on \(\alpha=\log_X r\) is \(d\alpha/[\alpha(1-\alpha)]\) for \(.001\le\alpha\le1/2\). Use fixed finite meshes with supremum of the polynomial square in each bin, the inherited ordinary switched BV bound on the physical-window endpoints, and \(\log q\le\log X\). A sufficiently fine fixed mesh suffices by continuity and the strict slack in .097. Actual \(y=2\log r\log s/\log^2(rs)=2\alpha(1-\alpha)+O(1/\log X)\) uniformly. Extend the nonnegative integral to \(\alpha=0\); the substitution \(y=2\alpha(1-\alpha)\) gives the stated measure. This extension is integrable since \(P(0)=0\).

The best fee certified by this bound among \(P(y)=y\sum_{i=0}^k a_i y^i\) with \(P(1)=1\) follows from rational linear algebra. Set
\[
 G_{ij}=\frac{2^{i+j+1}((i+j+1)!)^2}{(2i+2j+3)!},\quad
 a=\frac{G^{-1}{\bf1}}{{\bf1}^t G^{-1}{\bf1}} .
\]
The entries are the beta integrals \(\int_0^{1/2} y^{i+j+1}/\sqrt{1-2y}\,dy\). The matrix is positive definite and completing the square gives the minimum \(({\bf1}^tG^{-1}{\bf1})^{-1}\). The [exact verifier](verify_quadratic_detector.py) also checks \(\max_{[0,1/2]} |P|\le1/2\) by rational Bernstein coefficients on 32 intervals for all \(0\le k\le8\). Degrees 5, 6, 7, 9 give respective strict upper fees \(2.357\cdot10^{-8},6.873\cdot10^{-10},2.011\cdot10^{-11},1.727\cdot10^{-14}\) times \(M_n\). Powers of \(x(t),x(u)\) on the same \(q\) are required for the positive mixed moment. No assertion about their independence is needed. The folded small-modulus and original-window transfer implications in [the complementary signed note](ComplementaryFractionalParity.md) apply also to this bounded nonnegative observable.

The exact dominant-colour Selberg denominator improves .097 to **.0247** in the theorem. In both switched semiprime mothers use \(D=.4998,\ R=.2499\), and bound the true \(q\) condition by roughness through \(X^R\). The other high cutoffs are \(a=.104\) and \(c=.001\). The ratio of the switched high density to the original one is \(c/R+o(1)\). The retained denominator fraction is at least \(e^{-\gamma}(R-a-c)/R+o(1)\), by the exact one-colour interval and the Jensen computation in [the same-window companion calculation](DominantColourDoubleComposite.md). Thus both branches together cost \(2 e^\gamma c/(R-a-c)<.024586\) times the common integral, with a strict slack to .0247 for mesh and low-sieve errors. The same degree 5, 6, 7, 9 certificates now give \(<6.001\cdot10^{-9},1.751\cdot10^{-10},5.119\cdot10^{-12},4.398\cdot10^{-15}\), respectively, in the original \(M_n\) units.

## Lower total degree using diagonal polynomial sums

Write \(x=x(t),y=x(u)\). Put \(L_i(z)=T_i(4z-1)/T_i(3)\), \(L_0=1\), where \(T_i\) is the Chebyshev polynomial. The ordinary polynomial
\[
 R_d(x,y)=\sum_{i+j=d}L_i(x)L_j(y)-\sum_{i+j=d-1}L_i(x)L_j(y),
 \qquad F_d(x,y)=xy\,R_d(x,y)
\]
has total degree \(d+2\). Observe the **one** nonnegative mixed moment \(\sum_{q\in B_n}(\log q)F_d(x(t),x(u))^2\); its total polynomial degree is \(2d+4\). It equals the desired true count plus an unconditional false fee at most
\[
 \frac{.0247}{3}\,\eta_d^2\,M_n,\quad
 \eta_d=\max\left(\frac1{T_d(3)},\ \frac12
 \sum_{i+j\in\{d-1,d\}}\frac1{T_i(3)T_j(3)}\right).
\]
At \((1,1)\) there are \(d+1\) entries in the first diagonal and \(d\) in the second, so \(F_d=1\). On a prime and a semiprime, \(R_d(z,1)=L_d(z)\) by telescoping. With two semiprimes \(x,y\in[0,1/2]\) apply the triangle bound on both diagonals. Thus for any false point with a specified semiprime coordinate \(x\), \(|F_d|\le x\eta_d\); a third prime factor in either form kills \(F_d\) exactly. The true switched branch bound for the integral of \(x^2\) is .0247 times \(1/3\) as above. This proves the formula with no estimate of a two-point sign correlation.

The identity \(2T_i(3)=(3+2\sqrt2)^i+(3-2\sqrt2)^i\) gives amplitude \(O(d(3+2\sqrt2)^{-d})\). Along \(y=1\), the one-variable Chebyshev extremal property implies that the max on \([0,1/2]\) of any normalized total-degree-\(d\) polynomial \(R(x,1)\) with \(R(1,1)=1\) is at least \(1/T_d(3)\). The elementary alternation proof subtracts \(T_d(4x-1)/T_d(3)\): a strictly smaller max gives \(d\) roots between consecutive extremal points and another at \(x=1\), impossible for a nonzero polynomial of degree at most \(d\). The rate above is therefore optimal up to a polynomial factor in this uniform-amplitude class, without asserting optimality for the arithmetic integrals. The rational verifier gives total degree 16, 20, 24, 28 at costs \(<2.587\cdot10^{-8},4.350\cdot10^{-11},6.197\cdot10^{-14},7.994\cdot10^{-17}\) times \(M_n\). A simpler single-coordinate-in-the-sum alternative \(xy\,T_d(4(x+y)/3-1)/T_d(5/3)\) also works since any false live point has \(x+y\le3/2\), but the diagonal construction improves its asymptotic exponent.
