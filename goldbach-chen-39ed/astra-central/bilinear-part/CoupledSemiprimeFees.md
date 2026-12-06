# 真移位与第二实半素条件下的中心费用

Use \(D=.4998,\ R=D/2=.2499,\ a=.104,\ c=.001,\ h=.07,\ R_h=(D-h)/2=.2149\). All sums below are on the physical hard original \(n\) window, \(q\in I_q,\ q=b_n\bmod1050\), with genuine \(q\) weighted by \(\log q\), actual sorted semiprime factors and both left forms clean to \(Z=X^\kappa\). An additional true Chen mask of \(p=n-q\) can be kept in the sum, with the same upper bound because all weights in the upper estimates are nonnegative. Lower bounds and their explicit constants are not implicitly transferred to a changed left cutoff.

## Original \(t\)-designated center with both companions at the real target

Let \(M_n\) be exactly the original \(t\) high \(a\), \(v,u\) high \(c\) prime-mother unit. For a fixed closed interval \(I\subset(c,1/2)\) in the permitted original semiprime band, keep **all** of
\[
 t=q+6=rs,\ r<s\text{ prime},\quad \log_Xr\in I,\quad
 q=rs-6,\quad u=(rs+2)/5\text{ prime},\quad v=rs-4\in P_2 .
\]
The actual fee is bounded by \( .00204 M_n\int_I d\alpha/[\alpha(1-\alpha)]\) for sufficiently small fixed \(\kappa\) and sufficiently large \(X\). The coefficient follows by the following three disjoint cases, with fixed slack for the low sieve. In the true \((r,s)\) mother, local high roots of \(q,u,v\) are \(6,-2,4\), all nonzero and distinct. The low six original roots translate together by 6. The true shape measure is the original sorted double-prime measure, and \(\log q\le\log X\) absorbs its \(1/\log X\).

* If \(v\) is prime, relax the three true primes \(q,u,v\) to roughness through \(X^R\). The switched high density relative to \(M_n\) is \(ac^2/R^3\). The exact three threshold-one Dickman coordinates retain denominator fraction at least \(e^{-3\gamma}/6\).
* If \(v=k\ell\) with a true least factor \(X^c<k\le X^h\), mark \(rs=4\bmod k\). The true \(q,u,v/k\) all exceed \(X^{R_h}\). Away from \(k\), the root of \(v/k\) is exactly that of \(v\). At \(k\) drop its sieve test (and keep no primality assertion about a repeated factor); this changes the Euler model by \(1+O(1/k)\). The marked residue of \(rs\) is a unit, so it cannot contain \(r\) or \(s\) as a factor. The true product-prime BV bound now has total high-plus-mark level \(2R_h+h=D\). Including the low .00005 and fixed wheel still stays below .4999. Summing the uniform CRT contributions gives the additional factor \(\sum 1/(k-1)=\log(h/c)+o(1)\). High density ratio is \(ac^2/R_h^3\) and the same exact three-colour fraction applies.
* If \(v=k\ell\) has least prime \(k>X^h\), \(v\) itself is \(X^h\)-rough. Relax \(q,u\) to \(R\), leave \(v\) rough to \(h\). The retained fraction is at least \(e^{-2\gamma}(R-h)^2/(2R^2)\) by the threshold-one two-colour simplex and Jensen on the third colour of mean \(h\). The switched high ratio is \(ac^2/(R^2h)\).

These give total limiting coefficient
\[
 C_{\rm orig}\le
 6e^{3\gamma}ac^2/R^3+
 6e^{3\gamma}ac^2\log(h/c)/R_h^3+
 2e^{2\gamma}ac^2/[h(R-h)^2]<.002027 .
\]
All forced marks are single true factors of \(v\) on the same \(rs\), with no assumed independence between the two almost-prime conditions. The inherited weighted BV for the sorted \(rs\) mother applies after CRT grouping; multiplicities in the product moduli are bounded by a fixed divisor power. The switching intervals use real physical endpoints, constant affine shifts, and fixed minima \(r,s>X^c\). For \(I=[.29,.31]\) the actual log-weight costs \(<.000195M_n\); the original signed positive Chen weight costs \(<.000098M_n\) because this least factor already triggers its half mark. For the entire original center \([.105,.491]\) the raw charge is \(<.00431M_n\). One must compare such figures only with a lower bound retaining the same true companion masks.

## False fee in the \(v\)-designated positive joint moment

Now designate \(v\) as the \(a\)-rough \(P_2\) and \(t,u\) as \(c\)-rough, keeping the same numerical high unit because the three roots are distinct. For the notation \(x=x(t), y=x(u)\), \(F_d=xy R_d(x,y)\) and \(D_d=\sum_{i+j\in\{d-1,d\}}[T_i(3)T_j(3)]^{-1}\) of [the diagonal detector](QuadraticSemiprimeDetector.md), there is the sharper actual false-fee bound
\[
 \sum_{B_n}(\log q)F_d^2-N(n)
 \le \frac{M_n}{3}\left(\frac{.00060}{T_d(3)^2}+.000090\,D_d^2\right).
\]
Here \(N\) is the weighted count with \(t,u\) both true primes. When exactly one of \(t,u\) is semiprime, switch to its two true factors. The other form and \(q\) are both genuine primes, so a pair of \(R\)-colours, with remaining high \(v\) colour \(a\), gives \(2e^{2\gamma}c^2/(R-a)^2<.000299\) per branch. Along that axis \(|R_d|\le1/T_d(3)\). Switching on \(u=rs\) uses \(q=5rs-8\), \(v=5rs-6\), \(t=5rs-2\), interval of length \(|I_q|/5\) and wheel modulus 210 satisfying \(\phi(1050)=5\phi(210)\).

When both are actual semiprimes, switch to \(t=rs\) only once. Use \(|R_d|\le D_d\). For \(k=P^-(u)\le X^h\), mark \(rs=-2\bmod k\), keep the actual primality of \(q,u/k\) by relaxing both through \(X^{R_h}\), and retain \(v\) rough to \(X^a\). Again the CRT mark and high levels sum to \(D\). The two threshold-one colours retain fraction at least \(e^{-2\gamma}(R_h-a)^2/(2R_h^2)\), with high ratio \(c^2/R_h^2\). This time \(y^2=(2\beta(1-\beta))^2+O(1/\log X)\), \(\beta=\log_X k\). Its marked reciprocal sum is at most \(\int_c^h4\beta(1-\beta)^2\,d\beta+o(1)\le2h^2+o(1)\). For \(k>X^h\), \(u\) is rough through \(h\) and \(y^2\le1/4\); the \(R\)-threshold for \(q\) and mean \(a+h\) for the other two yields a contribution at most \(e^\gamma c^2/[4h(R-a-h)]\). In total the small- and large-\(k\) constants, exclusive of the \(r\)-shape integral, sum to
\[
 \frac{4e^{2\gamma}c^2 h^2}{(R_h-a)^2}
 +\frac{e^\gamma c^2}{4h(R-a-h)}<.000090 .
\]
The true sorted smaller factor of \(t\) supplies the common integral of \(x^2\), at most \(\int_0^{1/2}4\alpha(1-\alpha)d\alpha=1/3\). Total moment degrees 14, 16, 20, 28 now have true false charges \(<8.284\cdot10^{-9},3.775\cdot10^{-10},6.344\cdot10^{-13},1.166\cdot10^{-18}\) times \(M_n\). No actual shifted-prime lower bound or distribution of two simultaneous semiprime factorisations has been asserted.

[Rational numerical check](verify_coupled_fees.py) · [Physical semiprime BV and sorted shape](../../../tools/Chen39PrimeQSemiprimeBand.md) · [Exact Selberg denominator and low-sieve normalization](DominantColourDoubleComposite.md)

## 真半素权的二维有理优化

The same second switching yields a smaller true fee directly for **one** positive observable at each fixed total degree. Write \(F(x,y)=xy R(x,y)\), where \(R\) is a symmetric polynomial of degree at most \(d\), \(R(1,1)=1\). Put \(d\nu(x)=x\,dx/\sqrt{1-2x}\) on \([0,1/2]\), \(z(\beta)=2\beta(1-\beta)\), and \(Y=z(h)\). The three disjoint upper bounds just proved give the following quadratic upper functional in original \(M_n\) units:
\[
 \begin{aligned}
 \mathcal H(R)={}&
 s\int\!\big(R(x,1)^2+R(1,x)^2\big)\,d\nu(x)\\
 &+m\int\!\int_c^h z(\beta)^2 R(x,z(\beta))^2\,\frac{d\beta}{\beta}\,d\nu(x)\\
 &+\ell L_d\iint R(x,y)^2\,d\nu(x)\,d\nu(y),
 \end{aligned}
\]
where \(s=.000299,\ m=.000517,\ \ell=.000336\). The second line keeps the **actual** smaller prime \(k\) after switching \(t=rs\) and sums its CRT model in fixed \(\beta\) bins. Uniform continuity of the fixed polynomial and the strict slacks in \(s,m,\ell\) permit arbitrarily fine fixed bins before \(X\to\infty\). The last line treats \(k>X^h\) by the corresponding rough-\(h\) upper bound, using
\[
 \sup_{Y\le y\le1/2} y^2 R(x,y)^2
 \le L_d\int R(x,y)^2\,d\nu(y),\qquad
 L_d=\sup_{Y\le y\le1/2}y^2{\bf y}^tG_d^{-1}{\bf y}
\]
or any rigorous rational upper bound for this supremum. Here \({\bf y}=(1,y,\ldots,y^d)^t\) and \(G_d\) is the positive Gram matrix of this monomial basis against \(\nu\). The inequality follows from finite-dimensional Cauchy–Schwarz for every fixed \(x\).

All matrix entries are rational. Put \(\nu_j=2^{j+1}((j+1)!)^2/(2j+3)!\) and
\[
 m_j=2^{j+2}\sum_{r=0}^{j+2}(-1)^r{j+2\choose r}
               \frac{h^{j+2+r}-c^{j+2+r}}{j+2+r}.
\]
These are \(\int x^j d\nu(x)\) and \(\int_c^h z(\beta)^{j+2}d\beta/\beta\). In the basis \(B_{ij}=(x^iy^j+x^jy^i)/2,\ i\le j,\ i+j\le d\), form the matrix \(H\) by integrating each \(B_{ij}B_{kl}\) against the displayed functional. The rational verifier computes \(G_d^{-1}\), forms the univariate Christoffel polynomial \(y^2{\bf y}^tG_d^{-1}{\bf y}\), and bounds its sup by the largest of its Bernstein control values on 32 subintervals of \([Y,1/2]\). This substitutes a certified upper for \(L_d\). The gram of the last, strictly positive, measure makes \(H\) positive definite. The coefficient vector \(H^{-1}{\bf1}/({\bf1}^tH^{-1}{\bf1})\) has \(R(1,1)=1\) and true fee bounded by \(({\bf1}^t H^{-1}{\bf1})^{-1}M_n\). This is optimal within the stated quadratic upper functional. There is no claim that the actual arithmetical extremal fee attains that functional.

| Total degree of the single nonnegative moment \(F^2\) | Certified upper false fee divided by \(M_n\) |
|---:|---:|
| 10 | \(1.8870\cdot10^{-7}\) |
| 12 | \(9.7100\cdot10^{-9}\) |
| 14 | \(4.3610\cdot10^{-10}\) |
| 16 | \(1.8144\cdot10^{-11}\) |
| 20 | \(2.7133\cdot10^{-14}\) |
| 28 | \(4.4229\cdot10^{-20}\) |

In each case an actual lower estimate for \(\sum_{B_n}(\log q)F(x(t),x(u))^2\) exceeding the corresponding fixed fee by a positive multiple of \(M_n\) would supply the genuine all-right witnesses. No such lower estimate is known here. The [rational optimizer](verify_joint_gram.py) constructs the explicit polynomial for every displayed degree (the function optimal returns its basis and exact coefficients), checks every positive elimination pivot and verifies the exact normal equations. The [independent finite six-form audit](verify_live_joint_detector.py) is for the explicit diagonal detector of the preceding section; it checks genuine left Chen and all right integer factorizations but is not evidence for the asymptotic lower estimate.

### Exact large-factor kernel for every degree

In fact \(L_d\) is known in closed form. Set \(t=\sqrt{1-2y}\), so \(d\nu=(1-t^2)\,dt/2\) on \(0\le t\le1\) with orientation reversed. The degree-\(i\) polynomials in \(y\) given by \(P'_{2i+1}(t)\), with \(P_n\) the usual Legendre polynomials, form an orthogonal basis. The norm squared of \(P_n'\) for odd \(n\) here is \(n(n+1)/(2(2n+1))\), by the Legendre differential equation and \(\int_{-1}^{1}P_n^2=2/(2n+1)\). For \(U(t)=(1-t^2)P'_n(t)\), the equation gives \(U'=-n(n+1)P_n\), so
\[
 U''+k(t)U=0,\qquad k(t)=n(n+1)/(1-t^2).
\]
The function \(U^2+U'^2/k\) has derivative \(-k'U'^2/k^2\le0\) on \(0\le t<1\). Since odd \(n\) has \(U'(0)=0\), each term \(|(1-t^2)P'_n(t)|^2\) is bounded above by its value at zero. Thus the entire kernel \(y^2{\bf y}^tG_d^{-1}{\bf y}\) attains its maximum at \(y=1/2\), which is included in the true large-factor range. Using \(P'_n(0)=nP_{n-1}(0)\),
\[
 L_d=\sum_{i=0}^d\frac{(2i+1)(4i+3)}{4(i+1)}
   \left(\frac{\binom{2i}{i}}{4^i}\right)^2
   =\frac2\pi d+O(\log(2d)).
\]
The last bound also follows directly from Stirling. The rational verifier checks the analytic expression against the independent Bernstein upper computed for every displayed degree. This supplies the large-factor constant without any discretization assumption or degree restriction.

### A single signed ordinary moment with no positive false point

Since \(x,y\in\{1\}\cup[0,1/2]\), the degree-three polynomial \(xy(2x+2y-3)\) equals 1 at \((1,1)\) and is nonpositive everywhere else on this support. A positive sum of this particular polynomial on the true \(q,v\in P_2\) carrier already implies an actual right pair on that row. Quantitative transfer needs a positive margin in the supply units, and the low-degree negative contributions might mask a small true inventory.

For controlled negative mass, use the same optimal \(F=xyR\) with its verified false fee \(f_dM_n\), and take the ordinary polynomial
\[
 H_d(x,y)=(2x+2y-3)F(x,y)^2 .
\]
On the squarefree right carrier \(H_d\le1_{t,u\ {\rm prime}}\) pointwise and
\[
 0\le N(n)-\sum_{B_n}(\log q)H_d(x(t),x(u))\le 3f_dM_n .
\]
Every false value in this estimate is nonpositive and at least \(-3F^2\), which proves the inequality directly from the genuine coupled fees. Degrees 13, 17, 21 have negative-mass bounds \(2.914\cdot10^{-8},5.444\cdot10^{-11},8.140\cdot10^{-14}\) times \(M_n\). Thus a single one-sided ordinary signed mixed-moment estimate with a fixed positive margin suffices; there is no error threshold to subtract from the reported estimate itself. The loss bound certifies that, at any presumed fixed positive true supply scale, an appropriate fixed degree has the same positive scale. The polynomial is bounded on the carrier and can use the earlier [signed low-sieve bracketing](ComplementaryFractionalParity.md). No estimate on these actual mixed moments follows from the separate mothers.

A stronger quadratic gate is \(G(x,y)=3xy-x-y\). It equals 1 at \((1,1)\), and on either false axis it equals \(2x-1\) or \(2y-1\). On the double-semiprime square it lies in \([-1/2,0]\) by its four corner values. It pointwise majorizes the previous gate by \(3(1-x)(1-y)\). Multiplying \(F^2\) by this gate costs at most \(f_d M_n\) in negative mass. Alternatively, keep **exactly the old total degree** using
\[
 \mathscr H_R(x,y)=xy(3xy-x-y)R(x,y)^2,\qquad R(1,1)=1 .
\]
Its single-semiprime negative measure is \(\sqrt{1-2x}\,dx\) times the square on the corresponding axis. Its double-semiprime negative weight is \(xy(x+y-3xy)R^2\). On the marked branch retain this weight exactly against the true \(r\)-shape and \(k\)-label measure. On the unmarked large branch bound \(x+y-3xy\le1/2\) and use the Christoffel sup for \(\widetilde\nu=dx/\sqrt{1-2x}\) on the other coordinate. The three prefactors remain \(s,m,\ell\) above.

Explicitly let \(A_i=2^i(i!)^2/(2i+1)!=\int x^i d\widetilde\nu\), \(S_i=A_i-2A_{i+1}\), \(M_j=\int_c^h[2\beta(1-\beta)]^j d\beta/\beta\) for \(j\ge1\). For a monomial \(x^iy^j\) from expanding \(R^2\), the negative-mass upper functional is
\[
 s(S_i+S_j)+m[A_{i+1}M_{j+1}+(A_i-3A_{i+1})M_{j+2}]
 +\tfrac12\ell\widetilde L_d A_i A_j .
\]
The marked term results from expanding the nonnegative true negative weight; the possibly negative coefficient in its formula causes no loss of positive definiteness. Here
\[
 \widetilde L_d=\sup_{Y\le y\le1/2} y\,{\bf y}^t\widetilde G_d^{-1}{\bf y}
 =\frac12\sum_{i=0}^d(4i+1)\left(\frac{\binom{2i}i}{4^i}\right)^2,
 \qquad \widetilde G_{ij}=A_{i+j}.
\]
Indeed with \(t=\sqrt{1-2y}\), \(d\widetilde\nu=dt\) and the relevant orthogonal basis is the even Legendre family \(P_{2i}(t)\). Putting \(V(t)=\sqrt{1-t^2}P_n(t)\) gives \(V''+[n(n+1)/(1-t^2)+1/(1-t^2)^2]V=0\). For even \(n\), \(V'(0)=0\), and the increasing positive potential gives the same decreasing Sonin energy and hence the exact endpoint maximum.

The [rational signed optimizer](verify_signed_joint_gram.py) minimizes this explicit positive quadratic form with \(R(1,1)=1\), and returns the basis and coefficients as exact fractions. Total degrees 12, 14, 16, 20, 28 have negative mass \(<3.591\cdot10^{-8},2.2900\cdot10^{-9},1.200\cdot10^{-10},2.337\cdot10^{-13},4.809\cdot10^{-19}\) times \(M_n\). One positive signed moment therefore suffices for an actual point, or a lower bound by \(c_*M_n\) for the quantitative supply. These losses pertain to the designated \(v\)-high original normalization; they do not rely on replacing a signed term by an absolute first moment under a changed carrier.
