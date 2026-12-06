# A central open interval at exponent one quarter

Use the P19 construction, its positive part, and its main-term unit \(M_T\) as defined in `tools/Chen39PrimeQSemiprimeBand.md`. Uniformly for hard targets in the original window one may additionally require that any composite \(t=q+6=rs\), \(r<s\) prime, satisfy

\[
    \log_X r\notin[1249/5000,1251/5000].
\]

Indeed the shorter factor lies strictly below \(X^{1/3}\), so the original positive weight at an affected point is at most one half. For this interval, use the two-prime product mother sequence with the shorter factor restricted to the interval. On its support the sorting constraint is automatic. The two-endpoint PNT expansion gives coefficient \(\int_L^H dx/[x(1-x)]\); the same restricted prime product BV and mixed Selberg bound as in the small-end deletion yield upper cost at most

\[
   M_T\left[\frac{e^\gamma a}{D-4c}\frac{H-L}{L(1-H)}+o(1)\right].
\]

Here \(L=1249/5000,H=1251/5000,a=.104,D=.4998,c=.001\). Using \(e^\gamma<1.782\) gives cost strictly below \(.000802M_T\) asymptotically. Thus the original margin \(>.00162\) leaves \(>.000818\) before vanishing errors. Equivalently the new right mask forbids the interval before applying relative supply transfer; membership of the smaller factor in the interval depends on the right integer alone. This order preserves the true left Chen condition for all but a power-saving set of targets. All other original P19 conclusions apply, including multiplicity and the moving wheel modulo 1050. This uses the analytic inputs in the existing band note and does not imply positivity of the true prime subpopulation.
