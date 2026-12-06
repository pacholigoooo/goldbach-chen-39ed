# 多项式稀疏右库存的真陈左端转移

## 可检验的条件定理

Fix \(0<\lambda<.104\). There are positive constants \(\gamma,\rho,\alpha,c\), and an integer \(H\), depending on \(\lambda\) and the ranked left sieve, with the following implication. On the hard rows \(n=4,16\bmod30\) of \(X+\lfloor X/2\rfloor<n\le2X\) take the usual \(W=1050\) admissible class \(b=b_n\) for \(q\). For each needed wheel class choose a target-independent set \(S_b\) of **actual** right witnesses in \((\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]\). Require \(q=b\bmod W\), \(q,t=q+6,u=(q+8)/5\) prime, \(\Omega(v=q+2)\le2\) with all its factors \(>X^{.104}\), and right squarefreeness. Write \(K_b=|S_b|\) and assume \(K_b\ge X^{1-\gamma}\). For \(d\) coprime to \(W\), let \(\mu_d(a)\) be the multiplicative probability on the residue classes mod \(d\) made from the four surviving-root exclusions: at \(\ell^j\) assign mass \(1/[\ell^{j-1}(\ell-4)]\) to each lift of a class outside \(0,-2,-6,-8\bmod\ell\), and zero to other classes. In this paragraph only \(\ell\le X^\lambda\) occurs. Every actual \(q\) satisfies these exclusions. Suppose that for all sufficiently large \(X\), in each wheel,
\[
 \sum_{\substack{d\le X^\lambda\\(d,W)=1}}\tau(d)^H
 \max_{a\bmod d}\left|\,|S_b\cap(a\bmod d)|-K_b\mu_d(a)\,\right|
 \ll_\lambda K_b/(\log X)^3. \tag{1}
\]
Then outside \(O_\lambda(X^{1-\rho})\) hard targets, the same \(n\) has \(\ge cK_b/(\log X)^2\) distinct right witnesses from \(S_b\) for which \(p=n-q\) is truly Chen, \(p,p+2\) are both free of primes up to \(w=\lfloor(3\lfloor3X/5\rfloor)^{2\alpha}\rfloor\), and all six forms have squarefree total product. The possible forced factor 5 in \(q+8=5u\) occurs once. This gives the all-Chen conclusion on these rows under (1) and the indicated inventory. The two hypotheses are unproved for the desired actual right inventory. The permitted polynomial density loss is small and fixed, and the error in (1) is relative to the inventory's own mass. The left power cutoff stated here is the ranked cutoff \(w\). A different or larger right-supply cutoff \(Z\) need not hold for \(p+2\) after transfer.

## Genuine left Fourier input and dependence on mass

Set \(N=\lfloor3X/5\rfloor,\ B=3N,\ L=\log B\). For every \(n,q\) in these physical windows both \(p,q\in(N,2N]\) for sufficiently large \(X\). The ranked physical block gives, for each fixed large choice of shape \(b_0\) and then sufficiently large fixed rank \(Q\), a decomposition on \((N,2N]\)
\[
 \nu(p)\ge m(p)+U(p)-D(p),\qquad
 \sup_\xi|\widehat U(\xi)|\le N^{1-\sigma},\qquad
 m(p)\ge c_0\alpha^2 L\,1_{p,p+2\ {\rm clean\ to}\ w}.
\]
Here \(\alpha=Q^{-3}\), \(\sigma={\rm savingExponent}(\alpha)>0\), and \(\nu=L\) times the **actual** Chen and \(w\)-clean indicator, not a model prime weight. The transform runs over real frequencies and the functions are zero outside the physical block. For any \(S_b\) of size \(K_b\), continuous Parseval gives
\[
 \sum_n|(U*1_{S_b})(n)|^2\le N^{2-2\sigma}K_b. \tag{2}
\]
Thus even without (1), a sufficient condition is the one-sided **actual** model-minus-debit inequality \(((m-D)*1_{S_b})(n)\gg K_b/\log^A X\) outside an already power-small set. It costs \(O(X^{2-2\sigma}\log^{2A}X/K_b)\) further exceptional targets (and yields \(\gg K_b/\log^{A+1}X\) true left counts before removing common squares). A deterministic estimate for the full-right debit generally cannot be scaled by \(K_b/X\).

[Ranked block, canonical pointwise lower bound and support](../../../tools/QuantRowsToJoint39ExplicitFourier.lean) · [Actual definitions of the large square debit, rank, cutoff and real-frequency norm](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean)

## Paying the debit at the scale of \(K_b\)

For \(7<\ell\le w\), put \(g_\ell(n)=|\{n,n+2\}\setminus\{0,-2,-6,-8\}\bmod\ell|/(\ell-4)\), with the sets taken mod \(\ell\) before subtraction, and \(V(y)=\prod_{7<\ell\le y}(1-g_\ell(n))\). The wheel already cleans both left forms at \(2,3,5,7\). Uniformly in \(n\), \(0\le g_\ell\le2/(\ell-4)\), so this is an upper sieve of dimension at most two, \(V(w)\gg1/\log^2 X\). Take \(Q\) large enough that \(2\alpha\ll\lambda\). A lower beta sieve of level \(X^{\lambda/4}\) using (1) gives a \(w\)-clean count at least \(\tfrac12 K_b V(w)\). Upper sieving at any \(2\le y\le w\) gives model cost at most \(2 V(y)\) with the same level. This uses the fundamental lemma with the fixed small primes removed; class multiplicities for a squarefree sieve modulus are at most \(2^{\omega(d)}\) and are covered by (1).

For the ranked envelope we need the stronger bound, uniformly for \(2\le y\le w\),
\[
 \sum_{q\in S_b}1_{p,p+2\ {\rm clean\ to}\ y}\,\tau(p)^4\tau(p+2)^4
 \ll_\lambda K_b V(w)
 \left(\frac{1+\log X}{1+\log y}\right)^{D_\lambda}. \tag{3}
\]
A short-divisor proof keeps \(D_\lambda\) independent of the rank. Write \(F=p(p+2)\le 4X^2\). The number with multiplicity of its prime factors \(>X^{\lambda/8}\) is \(O_\lambda(1)\). Group the remaining prime factors successively into products \(d_i\le X^{\lambda/4}\), starting a new group when retaining the next factor would exceed this bound. Each completed group exceeds \(X^{\lambda/8}\), so there are \(O_\lambda(1)\) groups. By submultiplicativity of \(\tau\), for an exponent \(J=O_\lambda(1)\),
\[
 \tau(p)^4\tau(p+2)^4\le\tau(F)^8
 \ll_\lambda \sum_{d\mid F,\ d\le X^{\lambda/4}}\tau(d)^J .
\]
On a \(y\)-clean point every prime of \(d\) exceeds \(y\), and the wheel implies \((d,W)=1\). For a fixed such \(d\), use the beta upper sieve of level \(X^{\lambda/4}\) on left primes up to \(y\). Its labels \(e\) are coprime to \(d\), and the total modulus \(de\le X^{\lambda/2}\). At each \(\ell^j\parallel d\), the congruence \(\ell^j\mid p(p+2)\) has exactly two roots, because \(\ell>7\). Some may be disallowed by the right roots, which can only lower the model contribution. The summed model is bounded by
\[
 2K_b V(y)\prod_{y<\ell\le X^{\lambda/4},\,\ell>7}
 \left(1+\sum_{j\ge1}\frac{2(j+1)^J}{\ell^{j-1}(\ell-4)}\right).
\]
The log of this product is \(O_\lambda(1)+O_\lambda(\sum_{y<\ell\le X}\ell^{-1})\); finitely many small primes can always be absorbed. Also \(V(y)/V(w)\ll[(1+\log X)/(1+\log y)]^2\). The AP error after summing \(d,e\) is bounded by the left side of (1) for some fixed \(H=H(\lambda)\): there are at most \(\tau(de)\) splittings and \(2^{\omega(de)}\) root assignments, and the beta coefficients have modulus at most 1. This proves (3); \(O(K_b/\log^3 X)=o(K_b V(w))\).

The repository's pointwise envelope estimate for \(p,p+2\) bounds \({\rm errorWeight}\) by
\[
 \delta\,1_{\rm clean(w)}\tau(p)^4\tau(p+2)^4+
 \sum_j (2j+3)^2 2^{-\deg(b_0,Q,j)}
   1_{\rm clean(bottom(j))}\tau(p)^4\tau(p+2)^4 .
\]
The same source gives \((1+\log X)/(1+\log{\rm bottom}(j))\ll 2^{j+1}/\alpha\); endpoints \(<2\) may use (3) at 2 since the wheel cleans 2. Choose \(b_0>D_\lambda+3\) before choosing the large rank \(Q\). The source's geometric rank sum applied to (3) gives total envelope debit
\[
 \ll_\lambda C^3 L K_b V(w)\alpha^{-D_\lambda}
       (\delta+18\cdot2^{-Q}).
\]
The contribution from the other part of \(D\), namely \({\rm squares}(B,z,p)\), is uniformly \(\le L\,B/z\) for distinct \(p=n-q\). The ranked block guarantees \(z\ge B^{1/16}\). The rank parameters \(C=O(Q^s)\) and \(\delta={\rm rankError}(C_w,c,Q)\) obey the source's 'eventually_rank_left_cost' bound against every fixed power of \(Q\). Thus choose \(Q\) so that the envelope is \(<c_0\alpha^2 L K_b V(w)/8\). Then choose \(0<\gamma<\min(1/16,\alpha,2\sigma)\); the large-square part is \(o(LK_bV(w))\). This proves \(((m-D)*1_{S_b})(n)\gg_\lambda L K_b V(w)\) uniformly, with numerical constants pertaining only to the true ranked left decomposition.

[Pointwise envelope and geometric rank sum](../../../tools/QuantRowsToJoint39Debit.lean) · [Rank domination and cutoff comparison](../../../tools/Chen39CofactorRankDebit.lean) · [Dense transfer and the original coarse debit for comparison](../../../tools/Chen39CofactorChenTransfer.lean)

Apply (2) with threshold a fixed multiple of \(K_b/\log X\). The union over finitely many wheel classes has at most \(O_\lambda(X^{1-(2\sigma-\gamma)}\log^2 X)\) exceptions. A surviving row has \(\gg_\lambda K_b V(w)\) actual Chen left points. To enforce full squarefreeness, \(p+2=r^2\) costs \(O(\sqrt X)\) since \(\Omega(p+2)\le2\). Any shared prime of \(p+\beta\), \(\beta=0,2\), with \(q+a\), \(a=0,2,6,8\), divides \(n+\beta+a\) and is \(>w\) by left cleanliness. Each \(n+\beta+a\) has \(O_\alpha(1)\) such factors and each excludes \(O(X/w+1)\) possible right points. Within the two left forms their gcd is 1. Right squarefreeness and the wheel handle the rest. All these costs are \(o(K_b/\log^2X)\) by choice of \(\gamma\). For example \(\rho=(2\sigma-\gamma)/2\) absorbs the logarithms.

The AP estimate in (1) is a hypothesis about true right witnesses alone, with their physical support fixed before targets. It makes no signed Liouville or Fourier demand and allows fewer right witnesses than \(X/\log^4 X\). It still requires genuine simultaneous right primality, and it does not supply this inventory.

## Two inventories cover every hard residue at 7

Instead of a separate effective set for each selected \(b_n\), fix \(q=47\bmod150\) and split into \(S_3=\{q=3\bmod7\}\) and \(S_{24}=\{q=2,4\bmod7\}\). These exhaust the four-root-clean classes mod 7. For every \(n\ne1,3\bmod7\), use \(S_3\), on which neither \(p=n-q\) nor \(p+2\) vanishes mod 7. For \(n=1,3\bmod7\), use \(S_{24}\), on which **both** component classes clean the left forms mod 7. Thus it suffices to assume \(K_3,K_{24}\ge X^{1-\gamma}\) and (1) for these two sets, still omitting \(2,3,5,7\) from \(d\). No single class among 2 and 4 needs a prescribed mass, and a correlation between its label and residues at other primes cannot obstruct these target rows because the left condition at 7 is constant throughout the active set. Each of the two physical supports is frozen before its target class is inspected. The main proof then works verbatim with only two uses of (2).
