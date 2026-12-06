# 指定 \(v\in P_2\) 后的双合主质量与两条实际因子带

Use the exact physical window, right wheel, left low roughness and \(M_n\) of [the marked mother](DoubleCompositeMother.md), retaining \(q\) prime, \(v=q+2\) squarefree in \(P_2\), \(P^-(v)>X^a,\ P^-(t),P^-(u)>X^c\) for \(a=.104,c=.001,\ t=q+6,u=(q+8)/5\). Let \(B_n\) denote the total log-weight of that true inventory. Applying exactly the inherited forward and switched Chen bounds with \(v\) designated and omitting the optional companion debits gives \(B_n>.03522\,M_n\) on every hard target for sufficiently small fixed \(\kappa\) and all sufficiently large \(X\). The exact limiting-certificate lower coefficient is .035228191559695754. These units precede the relative transfer to true left Chen.

Let \(D=.4998,\ R=D/2=.2499\). For \(c\le\beta<b\le R\), consider one of \(m=t,u\) having no prime factor in \((X^\beta,X^b]\). Drop \(\Omega(v)\le2\) for an upper bound but keep actual prime \(q\) as the mother. The true local high exclusion for \(m\) now uses \(Z<\ell\le X^c\) and \(X^\beta<\ell\le X^b\). Additional Euler factors change the old high density by \(\beta/b+o(1)\). The high Selberg upper denominator can be analyzed with three independent colours: at \(\ell>Z\) the sum of all probabilities of a duplicated choice or a merged-vs-independent discrepancy is \(O(\sum_{\ell>Z}\ell^{-2})=o(1)\). Imaginarily adding the missing small or intermediate jumps only increases the log of a selected divisor and gives a conservative bound for the actual truncated denominator. With the standard Dickman variables \(D_i\) of mean 1 and density \(e^{-\gamma}\rho_D(x)\), the retained full-denominator fraction is therefore bounded below asymptotically by
\[
 \Pr\{bD_0+aD_1+cD_2\le R\}.
\]
This is the same arithmetic Selberg denominator normalization as the source three-colour sieve. The density of \(D_0\) equals \(e^{-\gamma}\) on \([0,1]\), and the density of \(D_1\) is everywhere at most \(e^{-\gamma}\). Put \(T=aD_1+cD_2\). Then
\[
 \Pr(bD_0+T\le R)
 \ge\frac{e^{-\gamma}}b\,\mathbb E[\min((R-T)_+,b)]
 \ge\frac{e^{-\gamma}}b\left(R-a-c-\frac{e^{-\gamma}(R-b)^2}{2a}\right).
\]
The second bound uses \(\min((R-T)_+,b)\ge R-T-(R-b-T)_+\), \(T\ge aD_1\), and
\(\mathbb E[(R-b-aD_1)_+]\le e^{-\gamma}(R-b)^2/(2a)\).
Consequently the log-weight with **no actual factor** in the designated band is asymptotically bounded by
\[
 H(\beta,b)M_n,\qquad H(\beta,b)=
 \frac{e^\gamma\beta}{R-a-c-e^{-\gamma}(R-b)^2/(2a)}
\]
whenever the denominator is positive. As usual a fixed slack in the numerical constants absorbs the low fundamental-lemma error by taking \(\kappa\) sufficiently small. Both colours can be debited separately from the same true \(B_n\). Since \(\gcd(t,u)=1\) on this wheel, the two surviving factors are distinct.

| Actual factor band on each of \(t,u\) | Whole-row lower bound in \(M_n\) units |
|---|---:|
| \(X^{.001}<r,s\le X^{.2499}\) | \(>.0106\) |
| \(X^{.0012}<r,s\le X^{.18}\) | \(>.0027\) |
| \(X^{.001}<r,s\le X^{.124}\) | \(>.00030\) |

Each actual marked form is \(\asymp X\), hence composite. There is no \(P_2(t)\) conclusion on this \(v\)-designated route. The two left forms are rough in these explicit coefficients. Freezing each resulting right set independently of the target and invoking the source transfer yields true Chen \(p\) outside a power-saving exceptional set with a fresh implied constant and the ranked left power cutoff. The crown of genuine double-composite points in [the signed complementary formula](ComplementaryFractionalParity.md) contributes at least \((1-c_e)(B_n-.0246 M_n)\); its \(>.0106(1-c_e)M_n\) lower bound can be used when only the absolute baseline is known.

For two prime companion endpoints \(t,u\), enlarge both high bands to \(R\). On the two threshold-one coordinates the full-denominator probability is at least \(e^{-2\gamma}\mathbb E[(R-aD_1)_+^2]/(2R^2)\), at least \(e^{-2\gamma}(R-a)^2/(2R^2)\) by Jensen. Thus the actual all-right prime/P2 log-weight is at most \((2e^{2\gamma}c^2/(R-a)^2+\epsilon)M_n<.000299M_n\) with sufficiently small \(\kappa\). This is an upper calibration, not a positive lower bound on joint primality.

## Arithmetic rejection of the coarse separate-marginal criterion

For the exact indicator \(W(v)=1_{\Omega(v)\le2}\), \(P(m)\le1_{m\ {\rm prime}}\) pointwise on the right-squarefree carrier. The **same-carrier** marginal sum satisfies
\[
 \sum_{q\in B_n}(\log q)(P(t)+P(u)-1)
 \le (.02460-.03522)M_n=-.01062\,M_n
\]
for sufficiently small \(\kappa\). Here the summation means the genuine carrier whose total log-weight is denoted \(B_n\). The previous standalone sufficient inequality with a tolerable negative allowance of \(2\cdot10^{-6}(1-c_e)M_n\) cannot hold. Moreover a double-composite lower bound of the Bonferroni form \(B_n-U_t-U_u\), where \(U_t,U_u\) are independent upper bounds for the corresponding prime marginal masses, cannot on its own put \(P(t)+P(u)-1\) above the joint-prime threshold. Indeed each signed positive marginal is at most its own \(U\). The exact positive complement is legitimate, and the double-composite theorem is unconditional, but computing only that Bonferroni lower bound loses precisely the overlap needed for this route. [A mixed-moment alternative with realistic positive threshold](QuadraticSemiprimeDetector.md) retains same-point information.

[Exact rational constants](verify_double_composite.py) · [Arithmetic normalization and Dickman density](../../../tools/Chen39CofactorP2Moment.md) · [Three-colour physical prime and switched bounds](../../../tools/Chen39PrimeQTwoCompanions.md)

## Actual double-composite companions back on the \(t\)-designated band

There is also a same-point conclusion directly on the original \(t=P_2\) carrier, with high \(t\) cutoff .104 and companion \(v,u\) cutoffs .001. The original Chen pointwise weight \(w_t=1-m_t/2-N_t/2\) has raw signed total \(>.03522M_n\) by the same inherited certificate. Write \(J\) for the event that each of \(v,u\) has an actual prime factor in \((X^{.001},X^{.2499}]\). Since \(w_t\le1\),
\[
 w_t1_J\ge w_t-1_{v\ {\rm has\ no\ mark}}-1_{u\ {\rm has\ no\ mark}}.
\]
Each rejected event costs \(<.01230M_n\) by the dominant single-colour estimate with the labels exchanged. Charge the original two eight-mark moment debits for \(\Omega(v),\Omega(u)\le19\) on this same restricted signed weight, using positivity of the debits and their original full-carrier upper bound \(<.002710M_n\). The two charged companion forms are thus genuinely composite, with an actual factor in the stated band and \(\Omega\le19\) counted with multiplicity.

On a true \(t=rs,\ r<s\), the remaining weight is at most one half if \(X^{.104}<r\le X^{.105}\) and at most one otherwise. The inherited switched-semiprime bound charges the former at \(<.003993M_n\) and the large tail \(X^{.499}\le r\le\sqrt{t}\) at
\[
 \frac{2e^\gamma a}{D-4c}\log(.501/.499)M_n+o(M_n)<.003001M_n .
\]
The remaining signed mass is \(>.00090M_n\) for sufficiently small fixed \(\kappa\). Its positive support consists of true \(q\), \(t\) either prime or a product of two distinct primes with \(X^{.105}<r<X^{.499}\), and \(v,u\) both genuinely composite with the above factors and multiplicities. The endpoints and the P19 charges use the [original sorted band and P19 certificate](../../../tools/Chen39PrimeQSemiprimeBand.md). The upper .499 here is weaker than .491 in the unmarked P19 theorem; the new requirement is two actual composite companions on the same right integer. This does not assert a true semiprime \(t\) itself. Transfer to genuine Chen \(p\) is again only with its own absolute constants.
