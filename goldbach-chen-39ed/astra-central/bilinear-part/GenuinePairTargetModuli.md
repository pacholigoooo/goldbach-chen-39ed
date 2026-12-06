# Genuine-pair dispersion in moving target residue classes

Choose one hard row \(n\equiv a\pmod{1050}\), its admissible right class \(b\), the physical right interval \(I_q=(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]\), and the left subinterval \(I_p=(3X/4,11X/10]\). For large \(X\) both lie in the required physical block and every sum lies in the original target window \((X+\lfloor X/2\rfloor,2X]\). Take arbitrary nonnegative weights \(A(p),B(q)\) on \(I_p,I_q\) and on the residue classes \(a-b,b\) respectively. In particular \(A\) can be the exact true-left-Chen indicator and \(B\) the exact right prime and companion conditions, or the actual central semiprime inventory. For the latter, the right sum runs over sorted prime labels \(r<s\), \(q=rs-6\), the indicated exponent interval, \(rs-6\) prime, and the two companion predicates on \(rs-4,(rs+2)/5\). Uniqueness of ordered factorization prevents repeated \(q\); the weight at that same \(q\) is paired with genuine \(A(p)\).

Write \(C_d(u)=\sum_{p,q} A(p)B(q)1_{p+q\equiv u\ (d)}\), \(A_0=\sum A, B_0=\sum B\). With \(e(t)=\exp(2\pi i t)\) let \(\mathcal A(v)=\sum_p A(p)e(vp)\), likewise for \(\mathcal B\). Put

\[
 C_{d,\le Y}(u)=\frac1d\sum_{k\mid d,\ k\le Y}\sum_{(j,k)=1}
 e(-ju/k)\,\mathcal A(j/k)\mathcal B(j/k).
\]

This includes frequency zero as \(A_0 B_0/d\). The whole \(C_d\) is obtained by including every divisor \(k\mid d\), by exact finite additive orthogonality. For \(1\le Y\le Q\le X\),

\[
 \sum_{Q<d\le2Q}\max_{u\bmod d}|C_d(u)-C_{d,\le Y}(u)|
 \ll \|A\|_2\|B\|_2 (X/Y+Q).
\]

Indeed after absolute values the total coefficient for a denominator \(k\) is bounded by \(\sum_{Q<d\le2Q,k\mid d}1/d\ll1/k\). The additive large sieve and Cauchy bound \(\sum_{k\sim K}\sum_{(j,k)=1}|\mathcal A(j/k)\mathcal B(j/k)|\ll(X+K^2)\|A\|_2\|B\|_2\). Divide by \(K\) and sum the dyadic denominators from \(Y\) to \(2Q\), giving the displayed inequality. A varying target class or arbitrary modulus subfamily requires no additional hypothesis.

For prime \(d\in(Q,2Q]\), the low-frequency part with \(Y=Q\) contains only zero. If \(A,B\) are indicators with masses at least \(X/\log^K X\), then for \(X^\eta\le Q\le X^{1-\eta}\) the exceptional prime moduli for which some target residue gets less than \(A_0B_0/(2d)\) actual pairs number at most \(O_{K,\eta}(QX^{-\eta/2})\). This follows because each bad prime modulus contributes \(\gg A_0 B_0/Q\) to the left hand side. The hypothesis on the right mass is logarithmic in accuracy and remains open for the desired narrow inventory. Compound moduli keep their small-denominator modes. Even for prime moduli each good residue may contain many targets, so this theorem does not establish that every target outside a power-saving exceptional set is represented.

This uses the ordinary [additive large sieve](https://doi.org/10.1112/S0025579300004708). No fixed-residue large-modulus theorem for multiplicative prime convolutions, or such a theorem at a moving CRT class, is needed.
