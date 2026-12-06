# A right-inventory criterion with logarithmic precision

Use the notation and dispersion lemma of `ReducedDenominatorDispersion.md`. Fix \(D=\lfloor\sqrt X\rfloor\), \(Z=\lfloor X^\kappa\rfloor\) with fixed sufficiently small \(\kappa>0\), and any fixed \(0<\eta<1/2\). Put \(Y=X^\eta\). For each \(7<\ell\mid P\), let \(A_\ell=\{0,-2,-6,-8\}\bmod\ell\). For squarefree \(d\mid P\), let \(\mu_d\) be uniform probability on the residues avoiding all the \(A_\ell\) for \(\ell\mid d\). For the actual desired right subset on the chosen row denote \(N=\sum B\) and \(B(d,a)=\sum_{q\equiv a\ (d)}B(q)\).

The following two hypotheses suffice for the difficult row, with the physical, right-roughness and squarefreeness premises of the existing transfer. They are not proved for the desired narrow inventory.

\[
 N\gg X V_4(Z),\qquad
 \sum_{d\le Y,\,d\mid P}2^{\omega(d)}\max_{b\;(d)}|B(d,b)-N\mu_d(b)|\ll N(\log X)^{-10},
\]

where \(V_4(Z)=\prod_{7<\ell\le Z}(1-4/\ell)\). Constants may depend on the fixed exponents. The zero frequency needs only a lower bound. No power-saving AP errors are assumed. In fact the proof only needs the one-sided signed low-frequency comparison in the preceding note. The stated BV criterion is a familiar stronger input that implies that comparison.

**Coefficients.** Write \(H_k=\{r\pmod k:r(r+2)=0\pmod k\}\) and \(s_k(j)=\sum_{r\in H_k}e(-jr/k)\). Each member of \(H_k\) has \(2^{\omega(m)}\) lifts to \(H_{km}\) for squarefree \(km\). Consequently the exact coefficient is

\[
 c_{k,j}=s_k(j)U_k/k,\quad
 U_k=\sum_{m\le D/k,(m,k)=1}\lambda_{km} 2^{\omega(m)}/m,\quad |U_k|\ll\log^2(2D).
\]

**Low-mode comparison.** Replace the real right additive transforms by \(N\widehat\mu_k(j)\). For the fixed reduced denominator \(k\) the primitive sum in the difference, before multiplication by \(U_k/k\), has modulus at most

\[
 2^{\omega(k)}\sum_{d\mid k} d\max_b|B(d,b)-N\mu_d(b)|.
\]

Indeed expand the Ramanujan sum \(\sum_{(j,k)=1}e(j(n-r-q)/k)=\sum_{d\mid (k,n-r-q)}d\mu(k/d)\) and sum over all \(r\in H_k\). The consistent marginals of the CRT product measure justify the identical expansion of the model. Swapping the \(d,k\) sums and using \(\sum_{m\le Y}2^{\omega(m)}/m\ll\log^2(2Y)\) gives total absolute error \(\ll N(\log X)^{-6}\), uniformly in \(n\).

**Model tail.** Let \(v_\ell(n)=|A_\ell\cap\{n,n+2\}|\). The model's primitive sum at \(k\), divided by \(N\), is the CRT product

\[
 \prod_{\ell\mid k}\frac{8-\ell v_\ell(n)}{\ell-4}.
\]

For each prime, the full sum over \(j\bmod\ell\) yields \(\ell(2-v_\ell)/(\ell-4)\); the removed zero mode contributes 2. The primitive Ramanujan sum for a squarefree product factors, as do its two CRT measures. Collisions \(v_\ell>0\) occur only at divisors of the nonzero integer \(G(n)=\prod_{a\in\{0,-2,-6,-8\}}(n-a)(n+2-a)\), which is \(O(X^8)\) in the physical window. Thus each local absolute factor is \(O(1/\ell)\) at good primes and \(O(1)\) at primes dividing \(G\). The tail above \(Y\), including the coefficient \(U_k/k\), has absolute size at most

\[
 \ll N\log^2(2D)Y^{-1/2}
 \prod_{\ell\nmid G}(1+C\ell^{-3/2})\prod_{\ell\mid G}(1+C\ell^{-1/2})
 \ll_\epsilon N Y^{-1/2}X^\epsilon.
\]

**Main term.** The full model is \(N\sum_d\lambda_dg_n(d)\) with multiplicative \(g_n(\ell)=(2-v_\ell)/(\ell-4)\). Its Euler product is exactly \(V_6(n,Z)/V_4(Z)\). The bound \(g_n(\ell)\le2/(\ell-4)\) gives a dimension-two sieve bound with an absolute constant, uniformly in the target. For sufficiently small fixed \(\kappa\), the combinatorial fundamental lemma with \(\log D/\log Z\) sufficiently large gives a pointwise lower weight with model at least half of this Euler product. The latter is \(\gg (\log X)^{-2}\) by the local bound. The low-mode comparison and the model tail consume \(o(N/\log^2 X)\); the actual tail has only \(O_\epsilon(X^{1-2\eta+\epsilon})\) exceptions at threshold \(c X V_6(n,Z)\) by the dispersion lemma. The transfer on the good targets then supplies actual left Chen endpoints for this same fixed right support. The transfer's own exceptional exponent may be smaller.

If one is free to shrink \(\kappa\) sufficiently far below \(\eta\), the stated ordinary BV hypothesis can instead be used directly at sieve level \(D=Y\). The dispersion argument allows \(\eta\) arbitrarily smaller than the already fixed roughness exponent and admits the preceding weaker signed criterion.
