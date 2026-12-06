# A one-moment sufficient condition with explicit parity leakage

For an integer \(m>1\), put \(J_\alpha(m)=\sum_{d\mid m}\mu(d)(1-\log d/\log m)^\alpha\), where \(1<\alpha=1+\varepsilon<2\). Write \(L(m)=J_2(m)=\Lambda_2(m)/(\log m)^2\). On squarefree integers \(L=1\) for a prime, \(L=2\log r\log s/(\log m)^2\) for an ordered pair of distinct prime factors, and \(L=0\) for three or more. Thus \(0\le L\le1\) and positive \(L(v)\) insists on \(\Omega(v)\le2\), with multiplicity as required.

**Pointwise lemma.** At every prime \(m\), \(J_\alpha(m)=1\). At every squarefree composite \(m\),

\[
 J_\alpha(m)=\lambda(m)R_\alpha(m),\qquad
 0<R_\alpha(m)\le \delta_\varepsilon:=1-2^{-\varepsilon}.
\]

To prove this, write the \(k\ge2\) distinct prime factors' relative logs as \(x_1,\ldots,x_k>0\), whose sum is one. The integral representation

\[
 y^\alpha=\Gamma(-\alpha)^{-1}\int_0^\infty(e^{-uy}-1+uy)u^{-1-\alpha}\,du
\]

follows by two integrations by parts (\(\Gamma(-\alpha)>0\)). Inclusion-exclusion cancels the constant and linear terms for \(k\ge2\), leaving \((-1)^k\Gamma(-\alpha)^{-1}\int_0^\infty\prod_i(1-e^{-ux_i})u^{-1-\alpha}\,du\). Split the indices into two nonempty groups of masses \(x,1-x\). In either group the product is at most one minus the exponential of minus its total mass times \(u\). The resulting binary integral is \(1-x^\alpha-(1-x)^\alpha\), at most \(1-2^{1-\alpha}\) by convexity. The actual Liouville sign here comes directly from the integer factorization. A prime power with one distinct prime factor need not meet the composite estimate, so squarefree support is important.

**Nonnegative right test.** Work in one fixed hard wheel row and its admissible right class with the original \(I_q\), and impose the four right low roughness predicates up to \(Z=X^\kappa\). Let \(C\) be their indicator, including the wheel and interval. Define

\[
 H(q)=C(q)1_{q\ {\rm prime}}1_{\rm right\ squarefree}\,
 L(q+2) J_\alpha(q+6)^2 J_\alpha((q+8)/5)^2.
\]

Let \(B(q)\) be the indicator on this same subset of genuine \(q,t=q+6,u=(q+8)/5\) primes and \(v=q+2\in P_2\). The two tests satisfy

\[
  0\le H\le1,\qquad B\ge H-\delta_\varepsilon^2 C.
\]

This is true on every integer: any false \(t\) or \(u\) has a squared leakage of at most \(\delta_\varepsilon^2\), and if \(v\) fails, \(H=0\). On a true point \(H=L(v)\le1\). Bounds are never transferred across different \(q\).

Write \(P_L(n,q)\) for the exact indicator that \(n-q,n-q+2\) pass the low sieve. There is an absolute \(C_6\) such that for sufficiently small fixed \(\kappa\) and all large \(X\),

\[
 \sum_{q\in I_q} C(q)P_L(n,q)\le C_6 X V_6(n,Z).
\]

For instance, one may take \(C_6=2\) by ignoring the wheel restriction in this upper bound. On integers the root system at every \(7<\ell\le Z\) has at most six roots and its density is their true union size over \(\ell\), including actual collisions. Use the dimension-six fundamental lemma upper weights of level \(X^{1/2}\): their relative Euler main error can be made less than \(1/4\) by decreasing \(\kappa\), uniformly in \(n\). The interval remainder is at most \(\sum_{d\le\sqrt X}6^{\omega(d)}\ll\sqrt X\log^5(2X)\). Use \(V_6\gg1/\log^6 X\). Removing the wheel from this *upper* estimate does not remove any admissibility assumptions from the actual inventory; congruence \(5\mid q+8\) may simply be dropped and its forbidden root for \(\ell>7\) written using \(q+8\). If calculated on the actual wheel instead, the Euler main term has the extra physical size factor \(|I_q|/(1050X)\).

For the actual left fibre this proves \(\sum BP_L\ge\sum HP_L-C_6\delta_\varepsilon^2X V_6\). In particular, use the lower left sieve and its reduced-denominator truncation from `ReducedDenominatorDispersion.md` on \(H\) only. For any arbitrarily small fixed \(\eta>0\), any fixed positive margin \(c_*\), it is sufficient that

\[
 S_{\le X^\eta}(H)(n)\ge (C_6\delta_\varepsilon^2+2c_*)X V_6(n,Z)
\]

outside a power-saving set. The unconditional large-denominator lemma disposes of the real tail outside a further power-saving set. The resulting genuine right inventory has relative rough supply \(\gg X V_6\), and the existing relative supply transfer supplies true left Chen primes. Only one bounded, nonnegative fractional-divisor moment with the actual prime \(q\) must be tested. For \(\varepsilon=.01\), \(\delta_\varepsilon^2<.000049\), and any smaller fixed \(\varepsilon\) is allowed. The moment's low-frequency lower bound is **not proved**. As \(\varepsilon\downarrow0\), \(J_\alpha\) tends to the ordinary normalized von Mangoldt detector on squarefree integers: this reduction does not obtain a prime tuple by varying the exponent after seeing a target.

**Single signed alternative.** If a frozen right mask \(K\le C\) additionally fixes true \(q\), squarefreeness and \(t\in P_2\), put \(W(q)=K(q)L(v)J_\alpha(u)^2\). Within \(K\), \((1-\lambda(t))/2\) is the exact same-point prime indicator for \(t\). Replace \(H\) by \(W(1-\lambda(t))/2\) in the preceding criterion. The single directional signed estimate now asks for the low-mode difference between \(W\) and \(W\lambda(t)\) to exceed twice the displayed right side. Its zero frequency contains \(\sum W\lambda(t)\) with all right predicates still present; its semiprime contribution is literally \(\sum_{r<s}W(rs-6)\) on the correct sorted physical band. Each summand that survives the projection and has prime \(u\) satisfies all the right requirements. No estimate of either quantity with a power-saving error is assumed, and no unrestricted Möbius or Liouville correlation provides this weighted contrast by itself.
