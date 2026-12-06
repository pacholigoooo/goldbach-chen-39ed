# A strictly cheaper actual semiprime upper bound on the interior [.44,.46]

Keep the original P19 right window, wheel and main-term unit \(M_T\). Write \(t=q+6=rs\) with sorted prime factors, \(.44\le\log_Xr\le.46\). Put \(D=.4998,a=.104,c=.001\), as in `Chen39PrimeQSemiprimeBand.md`. For any subinterval \(J\subset[.44,.46]\) of positive fixed length, the usual switched bound for the actual true \(q\) candidates in \(J\) can be replaced, in the successive large-\(X\), small-\(\kappa\) limits, by

\[
  M_T\;\frac{2e^\gamma a}{D-4c}\,
  \frac{1}{1+3\cdot10^{-10}}\int_J\frac{dx}{x(1-x)}.
\]

Equivalently any strictly larger coefficient is valid for sufficiently small fixed \(\kappa>0\) followed by sufficiently large \(X\). The gain is a deliberately conservative explicit lower bound. It is a decrease in the charged upper bound, not a proof that the full subinterval can be removed with the existing net margin. The charge pertains to the original weight and candidates, with the same four right roughness conditions and the same two low left conditions. The relative supply transfer gives genuine left Chen endpoints after admissible deletions of frozen right subsets.

## Two orthogonal upper-sieve weights

On the multiplicative two-prime sequence with \(t\in I_q+6\), write \(H_\ell(t)\) for the indicator of the forbidden high residue set. For \(Z<\ell\le X^c\) this is \(t\in\{6,4,-2\}\bmod\ell\); for \(X^c<\ell\le X^{D/2}\) it is \(t=6\bmod\ell\). In the reduced residue model these Bernoulli variables are independent with \(g_\ell=3/(\ell-1)\) or \(1/(\ell-1)\), respectively. Let \(h_\ell=g_\ell/(1-g_\ell)\), multiplicatively extended to squarefree high divisors. Define

\[
  f_d(t)=\prod_{\ell\mid d}\frac{g_\ell-H_\ell(t)}{g_\ell},\quad
  S_i(t)=G_i^{-1}\sum_{d\in\mathcal D_i}h(d)f_d(t),\quad
  G_i=\sum_{d\in\mathcal D_i}h(d).
\]

The old collection \(\mathcal D_0\) consists of all squarefree high divisors at most \(X^{.2499}\); this produces the usual optimal Selberg square. The new collection \(\mathcal D_1\), constructed below, has \(X^{.250005}<d\le X^{.250030}\). Every true \(q=t-6\) with the two companions passing the prescribed high sieve gives \(S_0=S_1=1\). Independence and centering give \(\mathbb{E}(f_df_e)=0\) for \(d\ne e\), \(\mathbb{E}(f_d^2)=1/h(d)\). Thus \(\mathbb{E}(S_i^2)=1/G_i\) and \(\mathbb{E}(S_0S_1)=0\).

Use the same nonnegative low upper sieve weight as in the original mixed upper bound; denote it by \(L^+(t)\). Its level is \(X^{.00005}\) and its primes are at most \(Z\). It majorizes the indicator of passing the target's true small roots and has disjoint local support from the high factors. The old square and the cross term \(L^+S_0S_1\) can both be evaluated on the *full* wheel \(1050\) by standard bilinear BV: the largest variable exponent is \(.2499+.250030+.00005=.49998<1/2\). The cross term's full-wheel model is exactly zero. In the only potentially super-half term \(L^+S_1^2\), nonnegativity permits enlargement from \(t\equiv b_T+6\pmod{1050}\) to \(t\equiv b_T+6\pmod{210}\). The main scale increases by \(\varphi(1050)/\varphi(210)=5\). All relevant low and high primes exceed 7 and their roots and densities are unchanged. The reduced squarefree wheel is essential to the large-modulus estimate below.

For any \(u+v=1\) with \(u,v\ge0\) this bounds the actual candidate count using \(L^+(uS_0+vS_1)^2\). Apart from the common low factor and negligible errors its upper-bound coefficient is \(u^2/G_0+5v^2/G_1\). Minimizing gives \(1/(G_0+G_1/5)\). The relaxation of the wheel occurred solely on an auxiliary nonnegative square, never on the candidates whose cost is being bounded.

## Lower bound for the additional mass

Include a divisor \(d=d_0p_1p_2p_3\) when the following disjoint factor conditions hold. All exponents below use base \(X\).

- \(d_0\) is squarefree with all prime exponents in \((\kappa,.003]\) and total exponent at most \(.015\).
- The prime \(p_1\) has exponent in \([.037,.038]\) and \(p_2\) in \([.070,.075]\).
- The prime \(p_3\) makes the total exponent lie in \((.250005,.250030]\); its own exponent is between \(.122005\) and \(.143030\).

Write \(G_{\rm all}=\prod_{Z<\ell\le X^{.2499}}(1+h_\ell)\). In the normalized \(h\)-measure on the dust primes \(Z<\ell\le X^{.003}\), the expected exponent of \(d_0\) is at most \(3(.001)+(.003-.001)+o(1)=.005+o(1)\) by Mertens, so more than .6 of their total weight satisfies the dust cap. Their unrestricted weight divided by \(G_{\rm all}\) tends to \(.003/.2499>.011\) as all omitted primes lie above \(X^c\). The first two core prime masses eventually exceed .026 and .066, by the logs of their range ratios. For each admissible \(d_0,p_1,p_2\), the last prime has a logarithmic-exponent interval of width .000025 and upper endpoint at most .143030. Its \(h\)-mass eventually exceeds .00017, uniformly, by Mertens at endpoints in a fixed compact positive exponent interval. The factors are in disjoint ranges, so there is no ordering divisor. Hence

\[
 \frac{G_1}{G_0}\ge\frac{G_1}{G_{\rm all}}>
 .011\cdot .6\cdot .026\cdot .066\cdot .00017 > 1.5\cdot10^{-9}.
\]

## The large-modulus step with the actual moving roots

Every new \(d\) is \(X^{.039}\)-densely divisible. The dust is \(X^{.003}\)-smooth. If a positive integer \(z\) is \(y\)-densely divisible and a prime \(p\le yz\) is appended, then \(pz\) is \(y\)-densely divisible: use old divisors up to \(z\), then \(z\) in the possible gap before \(p\), then \(p\) times old divisors. The three appends here satisfy the size conditions from \(.038<.039\), \(.075<.037+.039\), and \(.143030<.037+.070+.039\).

The expansion of \(S_1^2\) contains divisors of lcms of two new high divisors, because each \(f_d\) also contains divisors of \(d\). For an actual high modulus \(m\mid[d,e]\) with total low/high/210 modulus exceeding \(X^{.4999}\), it follows for sufficiently large \(X\) that \(m>X^{.49984}\). Hence \(de/m<X^{.00022}\). The product \(de\) of two \(X^{.039}\)-densely divisible integers is \(X^{.039}\)-densely divisible (use divisors of the larger for smaller scales and the smaller times divisors of the larger thereafter). If \(b\mid u\), every divisor \(w\mid u\) gives \(w/(w,b)\mid u/b\), so division by \(b\) degrades the dense-divisibility parameter by at most \(b\). It follows that \(m\) is \(X^{.03922}\)-densely divisible; multiplying by the disjoint smooth low modulus and wheel 210 preserves \(X^{.04}\)-dense divisibility. The total modulus is squarefree and below \(X^{.50012}\) eventually. The remaining moduli at most \(X^{.4999}\) use ordinary BV.

Apply D.H.J. Polymath's *New equidistribution estimates of Zhang type*, Definition 2.6(i) and Theorem 2.8(i), with \(\varpi=.0004,\delta=.04,\sigma=.065\). The parameter test is \(54\varpi+15\delta+5\sigma=.9466<1\). The short prime sequence has dyadic scale between \(X^{.44}\) and \(X^{.46}\), above \(X^{1/2-\sigma}\) and below \(X^{1/2-2\varpi-c'}\) for a fixed \(c'>0\); it satisfies Siegel–Walfisz. The long prime sequence is an allowed coefficient sequence. The usable level \(1/2+2\varpi=.5008\) exceeds .50012. The theorem, despite its “Type I” name, explicitly allows both sequences to be rough. It is uniform in a single coherent assignment of primitive residue classes at each prime dividing the squarefree moduli. [Definition 2.6 and Theorems 2.8–2.9](https://arxiv.org/pdf/1402.0811#page=10)

For a union of roots select independently and uniformly one of the actual nonzero allowed roots at each prime; use the fixed wheel residue for primes dividing 210. At a modulus \(m\), multiplying the expectation by the product of the root counts recovers the sum over all its roots. The bound uniform over coherent assignments therefore controls the latter after the usual divisor weights: both root numbers and lcm multiplicities are \(O(C^{\omega(m)})\). For each assigned class, weighted BV follows by Cauchy from the unweighted bound with arbitrarily large log exponent and the trivial second moment \(\sum_{m\le X^{.501}} C^{2\omega(m)}|\Delta(m)|\ll X\log^{O(1)}X\). For the latter, each sorted product has multiplicity one, so its residue-class count is at most \(X/m+1\), and its expected count at most \(X/\varphi(m)\). The circle of low roots uses the actual target-dependent union and drops zero because it has already been presieved on the multiplicative sequence. No prime divisor of a sieve modulus can equal either prime label, as all its prime divisors are at most \(X^{.2499}\) or belong to the fixed wheel, whereas both labels exceed \(X^{.44-o(1)}\).

The coefficients obtained on expanding either \(S_i\) are divisor-bounded with fixed constants: in absolute value a coefficient indexed by \(e\) is at most \((G_{\rm all}/G_i)\prod_{\ell\mid e}(1-g_\ell)^{-1}\). For the hyperbolic physical boundaries, subdivide the two prime variables into boxes of multiplicative width \(1+\log^{-C}X\). Boxes intersecting a boundary contribute only integers in an interval of length \(O(X/\log^C X)\); multiplicity one gives at most \(O(X/(m\log^C X)+1)\) in a single residue class. After summing divisor weights this is harmless for sufficiently large fixed \(C\). Rectangular box restriction preserves the short prime sequence's Siegel–Walfisz property by taking endpoint differences. There are only polylogarithmically many boxes. This establishes the claimed normalized improvement with the same two-endpoint mother mass and local Euler comparison already used by the band theorem.
