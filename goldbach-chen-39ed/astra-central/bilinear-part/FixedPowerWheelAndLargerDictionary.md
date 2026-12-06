# Lifting the exact wheel and enlarging the interior switched sieve

For the same original main-term unit, window, target classes and central slice \(J\subset[.44,.46]\) as in `CentralOrthogonalTypeI.md`, the baseline upper cost coefficient can be multiplied by

\[
 (1+.00014753)^{-1}.
\]

This uses a tailored fixed-wheel consequence of the proof of a published dispersion theorem. The conclusion concerns the upper cost of the actual semiprime candidates with true \(q=rs-6\) on the same high and low supports as the earlier central band. It has the same successive-limit meaning as the preceding note. It does not settle the full central band. Below \(F\) denotes the multiplicative convolution of the two genuine prime labels in a physical-boundary box, before filtering \(rs-6\).

## Why prime squares in this fixed wheel are allowed

Polymath's Type I theorem itself is stated for squarefree moduli and a short sequence satisfying full Siegel–Walfisz; simply twisting a prime by a character of conductor 25 does not satisfy that hypothesis. Use its proof with two replacements instead. All sieve moduli here have prime factors at most \(X^{.2499}\), below both prime labels. We take the bounded set of permitted prime factors in Polymath's theorem accordingly. Thus all the coprimality cuts in its small-modulus comparison are automatic for our two labels.

Choose a character \(\chi\) of order five modulo 25. On a fixed unit class modulo 5 it distinguishes its five lifts. For any unit \(b\),

\[
 1_{t\equiv b\ (25)}=\frac{1_{t\equiv b\ (5)}}5
 \sum_{j=0}^4\chi(t\bar b)^j.
\]

For \(j>0\) put \(F_j(t)=\chi^j(t)F(t)\). This is still a separated convolution with individual coefficients multiplied by \(\chi^j(r),\chi^j(s)\). For any squarefree \(d\) from the permitted family the sum of \(\chi^j\) on all unit 25-lifts of any compatible class modulo \((d,25)\) is zero: the latter modulus is either 1 or 5. Therefore the absolute discrepancy of \(F_j\) on a reduced class modulo \(d\) is at most

\[
 20\max_u|\Delta(F;u\bmod [25,d])| + \frac{|\sum_t F_j(t)|}{\varphi(d)}.
\]

The total twist is \(O_A(X/\log^A X)\) by the same unweighted estimate at modulus 25. For \(d\le\sqrt X/\log^{C(A)}X\), summing the displayed bound gives \(O_A(X/\log^A X)\) by ordinary bilinear BV for the *untwisted* prime product. Here \([25,d]\le25d\) and each output modulus has at most two squarefree preimages. This is valid also for subsystems of the squarefree family and for the smaller factor \(d'\) of a split modulus in that proof. The principal character case is ordinary prime-product BV.

Specifically, substitute the preceding untwisted calculation in (5.5) of Polymath's proof and for the \(\Delta_2\) estimate in Lemma 5.6. The latter applies ordinary BV at \(d'\asymp R\ll X^{-3\epsilon+o(1)}N\), with \(N\le X^{.46+o(1)}\), for every companion modulus \(q\); both labels are automatically coprime to \(q\), and \(\sum_{q\le 2Q}1/\varphi(q)\ll\log X\). The genuinely large-modulus remainder is the difference \(\Delta_0\) of two progression counts in (5.18). The reduction from (5.18) to Theorem 5.8 uses the coefficient divisor bounds and Cauchy; Theorem 5.8(i) explicitly only assumes that the short label is a coefficient sequence at scale \(N\). No Siegel–Walfisz property is needed in that theorem. If desired, for this \(\Delta_0\) part separate real and imaginary components of each twisted sequence by linearity; this step need not be applied to the small-modulus part, where the product twist is used intact. Consequently the uniform squarefree, densely-divisible dispersion bound applies to each \(F_j\) in these parameter ranges. Recombining the five components restores the full 1050 wheel, with its original factor of \(1/\varphi(1050)\). The prime 5 is present just once in the modulus seen by the squarefree exponential-sum estimate. [Small-modulus reduction](https://arxiv.org/pdf/1402.0811#page=42) · [Lemma 5.6 and (5.18)](https://arxiv.org/pdf/1402.0811#page=45) · [Theorem 5.8](https://arxiv.org/pdf/1402.0811#page=50)

## Enlarged admissible square

Take \(\varpi=.00325,\delta=.029,\sigma=.065\). Then \(54\varpi+15\delta+5\sigma=.9355<1\), and the whole short-label slice lies between \(X^{1/2-\sigma}\) and \(X^{1/2-2\varpi-.01}\). Keep the full old dictionary \(d\le X^{.2499}\). Add high divisors with exponent in \((.2501,.2531]\) that are \(X^{.021}\)-densely divisible, with the explicit subcollection below already sufficient.

The modulus in an actual square term divides the product of its two high dictionary divisors. Above the ordinary subhalf cutoff \(X^{.4999}\), removal of the wheel 210 and low level \(X^{.00005}\) leaves a squarefree high divisor \(m>X^{.49984}\) for large \(X\). If both factors are new, \(m\mid de\), and \(de/m\le X^{.5062-.49984}\). The product of the two dense integers is dense; division by a factor at most \(X^{.00636}\) therefore leaves \(m\) \(X^{.02736}\)-densely divisible. If only \(d\) is new, put \(g=(m,d)\). Then \(m/g\mid e\), \(g\ge m/e>X^{.24994}\), whereas \(e\le X^{.2499}\). Also \(d/g\le de/m\). Hence \(g\) remains \(X^{.02736}\)-densely divisible. Multiplying a \(y\)-densely divisible integer by any integer at most itself preserves \(y\)-dense divisibility by using its own divisors at smaller scales and the new factor times its divisors thereafter. This proves the assertion for \(m=g(m/g)\). The old–old terms are below half. The disjoint low modulus and the radical wheel are smooth and preserve the parameter \(X^{.029}\). The maximum full modulus exponent, apart from a constant factor, is \(.5062+.00005=.50625<.5065=1/2+2\varpi\).

Each rooted squarefree-modulus discrepancy is covered by the lifted estimate. For multiple roots, lcm coefficients, physical box cutoffs and diagonal multiplicities use the coherent randomized CRT and divisor-weight argument in the preceding note. Therefore the enlarged orthogonal Selberg square has full-wheel model \(1/(G_0+G_1)\), with no wheel loss, where \(G_1\) is the mass of the added divisors.

## A finite lower quadrature for \(G_1/G_{\rm all}\)

Use only dust primes with exponents in \((\kappa,.015]\), and dust divisors of total exponent at most .05. The mass of the unrestricted dust divided by \(G_{\rm all}\) tends to \(.015/.2499\). The expected total dust exponent is at most \(3(.001)+(.015-.001)+o(1)=.017+o(1)\). Markov leaves at least \(1-.017/.05-o(1)\) of its mass. Partition the surviving dust into 50 bins of width .001.

For a fixed bin, list higher core primes in strictly increasing, disjoint exponent bins of width .001 starting at .015. Allow at most one prime per such bin. Each appended prime's upper exponent is required to be at most the *lower* bound for the previous total exponent plus .021. This guarantees dense divisibility. Finally insert one more prime, larger than all preceding primes, filling the total exponent interval \((.2501,.2531]\). Enforce both the size ordering and the dense-divisibility condition at the worst endpoints. These rules guarantee unique descriptions and all selected primes remain below the old high-sieve cutoff. The local harmonic mass of a range \([u,v]\) is eventually at least \((v-u)/v\), since the limit is \(\log(v/u)\) and the ranges here have fixed positive width. For the adaptive last prime the lower bound is uniform over the allowed previous primes and dust.

`verify_lifted_dictionary.py` propagates the lower mass of each sorted-core bin state by its factor \((v-u)/v\), allowing skipped bins, and uses the worst denominator for the final width .003. Every propagation and summation uses integers scaled by \(10^{24}\) with division rounded downward. All 50 dust bins have core mass at least \(1862063549781790976841/(5\cdot10^{23})\). Multiplying by the two dust factors gives the strict successive-limit lower bound

\[
 G_1/G_0\ \ge G_1/G_{\rm all}\ > .00014753.
\]

The more precise certificate ratio before asymptotic errors is \(61448097142799102235753/416500000000000000000000000\). The computed margin relative to .00014753 is enough to absorb the asymptotic dust errors. Run the script with a standard Python 3 interpreter. This numeric quadrature establishes a model lower bound; it does not test the analytic BV and dispersion theorems computationally.
