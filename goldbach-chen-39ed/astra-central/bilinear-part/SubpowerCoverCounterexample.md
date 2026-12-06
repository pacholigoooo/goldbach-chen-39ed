# A subpower covering obstruction on nearly the full actual right inventory

Fix any one difficult target row modulo \(W=1050\), any actual right inventory \(R\) in its admissible physical right interval, and any finite family of nonnegative weight functions \(w_i(q)\) on \(R\) with positive total masses. The weights may include indicators of arbitrary subinventories such as congruence classes; their definitions and those subinventories can vary with \(X\). If \(R\) already satisfies any prescribed actual right predicates, every subinventory below inherits them literally.

Let \(y=\lfloor\sqrt{\log X}\rfloor\), \(M=\prod_{7<\ell\le y}\ell\) over primes and \(h=\varphi(M)/M\). Then \((M,W)=1\), \(h=o(1)\), and \(M\le y^y=X^{o(1)}\). For an arbitrary \(a\bmod M\) define

\[
 B_a=\{q\in R:(q-a,M)>1\}.
\]

Averaging uniformly over \(a\), the lost proportion of the \(i\)-th mass is exactly \(h\), because each \(q\) has precisely \(\varphi(M)\) excluded offsets. If there are \(H\) tests, the mean of the sum of their relative losses is \(Hh\). Choose one \(a\) with that sum at most \(Hh\). Each test then retains at least the fraction \(1-Hh\), uniformly for that same choice of \(a\). This conclusion holds even for a growing test family provided \(Hh=o(1)\). Include the constant weight among the tests to guarantee \(|B_a|=(1-o(1))|R|\).

For every \(n\) in the original target window, the fixed hard wheel row and the additional progression \(n\equiv a\pmod M\), every \(q\in B_a\) gives \(p=n-q\) divisible by some prime \(7<\ell\le y<p\). Hence *no* such \(q\) has prime left endpoint. The number of these targets is \(|I_n|/(WM)+O(1)=X^{1-o(1)}\) by the CRT; it exceeds every bound \(CX^{1-\delta}\) with fixed \(C,\delta>0\) for large \(X\).

Consequently generic transfer from right inventories cannot use just a zero-frequency lower bound, or near-perfect preservation of a fixed finite set of nonnegative statistics. It must detect the covering pattern or impose additional structure on the *complete* specific right inventory. This does not give a counterexample to 39ed itself: the removed elements of the full right inventory could represent these targets. The obstruction uses genuine left compositeness, independently of the rough-left auxiliary estimates.

## What polylogarithmic progression information already rules out

Suppose the actual fixed right inventory has \(N=|R|\gg X/\log^K X\). In the notation of `RightLowAPCriterion.md`, suppose that for \(D_0=(\log X)^B\) its four-root model satisfies

\[
 \sum_{d\le D_0,\ d\mid P(Z)}2^{\omega(d)}\max_b|R(d,b)-N\mu_d(b)|
 =o\bigl(N/(\log\log X)^2\bigr).
\]

Take \(B/(K+2)\) sufficiently large, with \(Z=X^\kappa\) fixed as above. Then uniformly for any target \(n\) and any proposed cover modulus \(m\le X^C\) coprime to 210 (or with its wheel primes already admissible), at least \(\gg N/(\log\log X)^2\) right endpoints satisfy \(((n-q)(n-q+2),m)=1\).

Indeed choose \(z_0=(\log X)^{K+2}\) and use a lower combinatorial sieve only on the primes \(7<\ell\mid m\) with \(\ell\le z_0\). Its local forbidden probability is at most \(2/(\ell-4)\), with the exact probability \((2-v_\ell(n))/(\ell-4)\). Hence its main Euler factor is uniformly \(\gg1/(\log z_0)^2\); the dimension-two fundamental lemma at \(D_0\), and the assumed AP remainder bound with its \(2^{\omega(d)}\) roots, leave the asserted order of endpoints. The additional prime divisors of \(m\) above \(z_0\) are at most \(C\log X/\log z_0\) in number. Each deletes at most \(2(O(X)/z_0+1)\) actual integers, so together they cost \(O_C(X\log X/(z_0\log z_0)+\log X)=o(N/(\log\log X)^2)\). This eliminates a common-modulus covering argument; it is insufficient by itself to establish a power-saving exceptional set of individual targets.
