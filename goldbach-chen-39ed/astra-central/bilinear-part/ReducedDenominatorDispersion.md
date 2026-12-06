# Large reduced denominators in the actual right-inventory convolution

Fix one hard row modulo 1050 and its admissible right row. Write \(I=(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]\), and let \(0\le B(q)\le1\) be any fixed physical right support, zero off this interval and the chosen residue. It can include exact primality of all required right linear forms and actual multiplicities of the companion, or exactly the sorted central \(t=rs\) mask, with \(B(rs-6)\) retaining \(rs-6\) prime. All assertions about that mask are on the same integer. For the application to existing supply transfer also retain its right roughness and squarefreeness predicates.

Take \(P=\prod_{7<\ell\le Z}\ell\), \(D\le\sqrt X\), and real \(|\lambda_d|\le1\) supported on \(d\mid P,d\le D\). Put \(L(m)=\sum_{d\mid m(m+2)}\lambda_d\). For the supply deduction choose pointwise lower sieve weights \(L(m)\le1_{(m(m+2),P)=1}\). Such coefficients can be chosen by the combinatorial lower sieve. The dispersion inequality itself does not need this property.

Let \(e(x)=\exp(2\pi i x)\), \(\widehat B(\alpha)=\sum_q B(q)e(-q\alpha)\), and let \(\mathcal H_d=\{u\pmod d:u(u+2)=0\pmod d\}\). Expand the actual detector using additive orthogonality and collect *reduced* denominators. The complete result is

\[
 S(n)=\sum_q B(q)L(n-q)=\sum_{k\le D}\sum_{(j,k)=1} c_{k,j}e(jn/k)\widehat B(j/k),\qquad
 c_{k,j}=\sum_{k\mid d}\frac{\lambda_d}d\sum_{u\in\mathcal H_d}e(-ju/k).
\]

Here the inner fractions modulo 1 include \(0/1\) once. Hence the actual zero frequency is \(c_{1,0}\sum B\) with \(c_{1,0}=\sum_d\lambda_d2^{\omega(d)}/d\). Averaging over targets changes neither the genuine \(B\) nor this total. In the semiprime version the zero-frequency factor is \(\sum_{r<s}B(rs-6)\), with prime labels, the chosen exponent band, the product window and wheel imposed in the summation; in particular the true prime indicator is still present.

**Dispersion lemma.** Let \(S_{\le Y}\) truncate the previous display at \(k\le Y\). For any \(1\le Y\le D\), and any interval \(J\) of length \(O(X)\),

\[
 \sum_{n\in J}|S(n)-S_{\le Y}(n)|^2
 \ll_\epsilon X^{2+\epsilon}Y^{-2}\sum_q B(q)^2.
\]

Indeed \(|\mathcal H_d|=2^{\omega(d)}\), and summing \(2^{\omega(m)}/m\le\tau(m)/m\) gives \(|c_{k,j}|\ll 2^{\omega(k)}\log^2(2D)/k\). The reduced fractions with denominator at most \(D\) have separation at least \(1/D^2\) modulo 1. The dual additive large sieve bounds the left side by \(O(X+D^2)\sum_{k>Y,j}|c_{k,j}\widehat B(j/k)|^2\). The primal large sieve on the actual \(B(q)\) bounds the remaining sum of \(|\widehat B|^2\) by \(O(X+D^2)\sum B^2\); use \(2^{\omega(k)}\ll_\epsilon X^\epsilon\) and relabel epsilon. This argument continues to hold for the true signed right coefficients if the norm is replaced by \(\sum|B|^2\).

**A low-denominator sufficient input.** Fix arbitrarily small constant \(0<\eta<1/2\), put \(Y=X^\eta\), and use \(D\in[Y,\sqrt X]\). It suffices to establish, for the same narrow right inventory and some \(c>0\),

\[
 S_{\le Y}(n)\ \ge 2c X V_6(n,Z)
\]

throughout each desired row, allowing an additional power-saving exceptional set. This is a one-sided logarithmic-scale condition on data \(B(q)\) in progressions with moduli at most \(X^\eta\). It permits cancellation between distinct low frequencies and needs neither power accuracy in the right total nor a distribution estimate for larger moduli. Since \(V_6(n,Z)\gg(\log X)^{-6}\) uniformly by the six-root bound for primes greater than 7 and Mertens' product, and \(\sum B^2\ll X\), Chebyshev gives at most \(O_{\eta,\epsilon}(X^{1-2\eta+\epsilon})\) failures of \(S(n)\ge c X V_6(n,Z)\). Every admissible \(n-q\) is automatically in the physical left block, so the pointwise lower sieve implies this is sufficient relative rough supply. Restrict the target finset to the good targets before invoking the existing true-left-Chen supply transfer, and unite its own exceptional set with the discarded targets. The transfer's right hypotheses, including right roughness, must hold literally. The lemma does not supply the low-frequency inequality for the three-prime right inventory.

The classical additive large sieve and its dual give the two stated norm bounds. See [Montgomery and Vaughan, The large sieve](https://doi.org/10.1112/S0025579300004708). The weights can use the pointwise lower beta sieve, e.g. [Koukoulopoulos, *The distribution of prime numbers*, Chapter 19](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf). The application requires the higher-dimensional relative transfer already present in `Chen39CofactorChenTransfer.lean`.
