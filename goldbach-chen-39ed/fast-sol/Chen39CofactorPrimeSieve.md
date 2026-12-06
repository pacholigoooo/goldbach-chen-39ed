# 强制五分支的真素余因子下界

设 \(n\in\mathrm{ChenPowerRows.window}(X)\)，且 \(n\equiv1,4\pmod 5\)。取
\[
J_X=(\lfloor X/6\rfloor,\lfloor7X/40\rfloor]\cap\mathbb N,\qquad
u\equiv11\pmod{30},\quad q=5u-8,\quad p=n-q,\quad t=q+6.
\]
每个 \(X\ge480\) 时，整个 \(J_X\) 都把 \(p,q\) 送入原来的物理盒 \((\lfloor3X/5\rfloor,2\lfloor3X/5\rfloor]\)。五个伴随式为
\[
F_n(u)=(5u-8)(5u-6)(5u-2)(n+8-5u)(n+10-5u).
\]
每一式在固定轮模 \(30\) 上为单位，且 \(q\equiv47\pmod{150}\)。素数 \(u\) 自动给出该分支的真 \(P_2\) 条件 \(q+8=5u\)。[窗、轮模与局部根的 Lean 核验](Chen39CofactorPrimeSieve.lean)

## 单个真素权可以支持幂次粗糙筛

设 \(\Lambda_{\mathbb P}(u)=1_{\{u\text{ 素}\}}\log u\)。对素数 \(\ell\ge7\)，令 \(\rho_n(\ell)\) 为 \(\ell\) 的单位类中满足 \(F_n(u)=0\bmod\ell\) 的个数。乘以 \(5\) 后，五根分别位于 \(8,6,2,n+8,n+10\)，因此 \(0\le\rho_n(\ell)\le5\)。取 \(D=X^{9/20}\)，只考虑由 \(\ell\ge7\) 构成的平方自由 \(d\le D\)。因 \(u\asymp X\) 且 \(d\le D\)，每个有真素权的 \(u\) 都是模 \(d\) 单位。CRT 把条件 \(d\mid F_n(u)\) 化为 \(\rho_n(d)=\prod_{\ell\mid d}\rho_n(\ell)\) 个模 \(30d\) 的约化类。由两端的单素权估计，
\[
\sum_{\substack{u\in J_X\\u\equiv11\ (30)\\d\mid F_n(u)}}\Lambda_{\mathbb P}(u)
=\frac{\#J_X}{\varphi(30)}\prod_{\ell\mid d}\frac{\rho_n(\ell)}{\ell-1}
+R_n(d).
\]
若 \(L=\lfloor X/6\rfloor,\ U=\lfloor7X/40\rfloor\)，并记 \(E_T(M)\) 为官仓的端点误差，则
\[
|R_n(d)|\le 5^{\omega(d)}
\bigl(E_U(30d)+E_L(30d)+\psi(U)-\vartheta(U)\bigr).
\]
条件 \(30D\le L^{19/40}\) 对充分大的 \(X\) 成立，所以官仓 Bombieri–Vinogradov 可对两端取指数 \(19/40\)。它直接支付不带 \(5^{\omega(d)}\) 的和。对单个端点，平凡估计为 \(E_T(30d)\ll X\log X\,2^{\omega(d)}/d\)。故
\[
\sum_{d\le D}5^{\omega(d)}E_T(30d)
\le
\left(\sum_{d\le D} E_T(30d)\right)^{1/2}
\left(\sum_{d\le D}25^{\omega(d)}E_T(30d)\right)^{1/2}.
\]
第二个平方和内的和为 \(O(X\log^{51}X)\)，因为 \(50^{\omega(d)}=\tau_{50}(d)\) 对平方自由 \(d\) 成立，且 \(\sum_{d\le D}\tau_{50}(d)/d\le(1+\log D)^{50}\)。提高 BV 的对数指数即可使两端加权误差为任意 \(O_B(X/\log^B X)\)。素数幂修正用 \(\psi(U)-\vartheta(U)\ll\sqrt X\log X\) 及 \(\sum_{d\le D}5^{\omega(d)}\ll D(1+\log D)^4\)，得到 \(O(X^{19/20}\log^5 X)\)。所有和都可以扩到全部平方自由 \(d\le D\)，从而常数对 \(n\) 一致。 [官仓 BV 声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/RoughFifthMass.lean#L43576) · [逐类真实素权误差](Chen39CofactorPrimeSieve.lean)

局部密度 \(g_n(\ell)=\rho_n(\ell)/(\ell-1)\le5/(\ell-1)\)。对 \(\ell\ge7\)，
\[
(1-5/(\ell-1))^{-1}=(1-1/\ell)^{-5}(1+O(\ell^{-2})).
\]
因此 Mertens 乘积及收敛尾给出维数 \(5\) 的 Iwaniec 条件，常数对 \(n\) 一致；局部积下界为 \(\gg(\log z)^{-5}\)。取 \(z=X^{1/50}\)，筛级与截断之比为 \(\log D/\log z=22.5\)。Koukoulopoulos 定理 19.1 的维数 \(5\) 门槛 \(1+2/(e^{0.53/5}-1)\) 小于 \(20\)。将上述余项代入下筛，得到筛后真素权质量 \(\gg X/\log^5 X\)，故每个硬目标有 \(\gg X/\log^6 X\) 个不同的真素数 \(u\in J_X\)，且五个伴随式的每个素因子都大于 \(X^{1/50}\)。 [Koukoulopoulos 定理 19.1](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf#page=206)

还可要求六式的全积平方自由。若 \(\ell^2\mid F_i(u)\)，则 \(\ell>z\)、\(\ell\ll\sqrt X\)，且因斜率为 \(\pm5\)，它只占模 \(\ell^2\) 的一类。合计删除 \(O(X/z+\sqrt X)\)。两个伴随式共有素因子 \(\ell>z\) 时，\(\ell\) 整除某个非零定值，例如 \(n+i,n+8,n+10\) 或两个小移位之差。每个非零定值至多有 \(O(1)\) 个大于 \(z\) 的素因子，每个又只占一个模 \(\ell\) 类，合计 \(O(X/z)\)。\(q+8=5u\) 中的 \(5\) 只出现一次，其他五式在轮模上已避开 \(5\)。若素数 \(u\) 也整除某个伴随式，则它整除该式在 \(u=0\) 时的非零常数项。由于 \(u\asymp X\)，这一步至多再删 \(O(1)\) 个候选。总扣减量是原下界的 \(o(1)\) 倍。对充分大的 \(X\)，其余五个伴随式各至多有 \(50\) 个素因子，因为它们小于 \(X^{51/50}\)。

Lean 还给出独立的 CRT 正下界。对任意固定 \(A>0\)，充分大的每个 \(X\)，任意目标 \(n\) 和任意由不小于 \(7\) 的素数组成的有限集合 \(P\)，若 \(M=30\prod_{\ell\in P}\ell\le(\log X)^A\)，则 \(J_X\) 中至少有 \(X/(480M\log X)\) 个真素数 \(u\equiv11\pmod{30}\) 同时避开 \(P\) 的全部五式禁根。该证明选一个约化 CRT 类，用已核的 BV、真实素权的区间首尾差以及 \(\psi-\vartheta\) 代价直接得出。幂次截断的上述推导使用了高维筛基本引理。 [Lean CRT 与正下界](Chen39CofactorPrimeSieve.lean)

## 仍缺的真实陈耦合

若转以 \(u\) 为素的真候选保留 \(q\) 与 \(p\) 的真陈标记，再要求 \(t\) 为素，实际余项变成
\[
\sum_{\substack{u\in J_X,\ u\equiv11\ (30)\\d\mid F_n(u)}}
\Lambda_{\mathbb P}(u)\,
1_{\{\mathrm{Chen}(5u-8),\ \mathrm{Chen}(n+8-5u)\}}
\Lambda_{\mathbb P}(5u-2)-\mathcal M_{n,X}(d).
\]
需要在与目标主项匹配的尺度上控制这项的加权模数和，或给出保留同样标记的等强度切换余项。真实右端库存的边际量已包含
\[
\sum_{\substack{u\in J_X\\u\equiv11\ (30)}}\Lambda_{\mathbb P}(u)
\,\Lambda_{\mathbb P}(5u-8)\,\Lambda_{\mathbb P}(5u-2)\,
1_{\{\Omega(5u-6)\le2\}}.
\]
现有 BV 在裸 \(u\) 素权上支付 \(R_n(d)\)，增加这些真标记后的边际下界与分布仍缺。对 \(t\) 的切换若写 \(5u-2=ab\)，余下伴随式变成 \(ab-6,ab-4,n+6-ab,n+8-ab\)，真 \(u\) 权在 \((ab+2)/5\)。官仓的单陈切换处理的是原基素数的 \(+2\) 伴随式。Green–Tao 线性型定理的有限复杂度条件也排除了这里互相仿射相关的 \(u,5u-8,5u-2\)，即使把 \(n\) 加作变量仍然如此。 [原单陈切换](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L34291) · [Green–Tao 的有限复杂度假设](https://arxiv.org/abs/math/0606088)
