# P₃ 右权和原六根密度

设 \(N=\lfloor3X/5\rfloor\)、\(B=3N\)、\(\alpha_Q=Q^{-3}\)。仓内的 \(w=\mathrm{smallCut}(B,Q)\) 是 \(\lfloor B^{2\alpha_Q}\rfloor\)。另设 \(Z_0=\lfloor X^\kappa\rfloor\)，其中 \(\kappa>0\) 是非均匀筛选定的固定小指数。高截断为 \(Z=\lfloor X^a\rfloor\)，\(a=1/4-\eta\)。先选 \(\eta,\kappa\)，再取足够大的固定秩 \(Q\) 使 \(2\alpha_Q<\kappa\)。

右权 \(R_X(q)\) 在以下条件同时成立时取 \(1\)，否则取 \(0\)。

- 有 \(u\in J_X\) 为真素数，\(u\equiv11\pmod{30}\)，且 \(q=5u-8\)。
- \(q,q+2\) 避开不超过 \(Z_0\) 的素因子。\(q+6\) 是平方自由 \(P_3\)，且避开不超过 \(Z\) 的素因子。
- 四个右式 \(q,q+2,q+6,q+8\) 的乘积平方自由。

此权在选目标前已经固定。\(q+8=5u\) 恰有两个素因子。对原窗口的困难目标，\(J_X\) 的全部候选都使 \(q,p=n-q\) 在原物理盒。非均匀 Richert 下界在此固定右权上再要求 \(p,p+2\) 也粗至 \(Z_0\)。[非均匀筛](Chen39NonuniformCofactorSieve.md) · [Lean 零一权与真实支撑](Chen39CofactorRightWeight.lean)

## 右下界的同尺度换算

记 \(V(n,y)=\mathrm{density}(\mathrm{rightRoots}(n),y)\)，\(G(y)=1+\log(y+1)\)，以及
\[
P_{>7}(y)=\prod_{7<\ell\le y}\left(1-\frac1\ell\right).
\]
所有乘积仅取素数。根据六根和单位类的逐素数恒等，模 \(30\) 的小块主积为
\[
 V_0(n,Z_0)=c_7(n)\frac{V(n,Z_0)}{P_{>7}(Z_0)},\qquad \tfrac16\le c_7(n)\le 1 .
\]
\(c_7(n)\) 是素数 \(7\) 上的单位通过率。官仓的六根积跳过了 \(7\)。也可以预先在模 \(210\) 选约化类避掉这五根，此时 \(c_7=1\)。每个困难目标至少有一个这样的类，起始规模统一于这些有限类。附加可容的 \(M\le(\log X)^A\) 约化类会把对应素因子的局部因子从积中删去，只增加小块存活率，主项另带 \(1/\varphi(M)\)。

线性块的通过率满足
\[
 V_1(Z_0,Z)=\prod_{Z_0<\ell\le Z}\left(1-\frac1{\ell-1}\right)
 \asymp\frac{G(Z_0)}{G(Z)} .
\]
Mertens 区间积给出这个比例，因子与 \(1-1/\ell\) 的比为 \(1+O(\ell^{-2})\)。六根从 \(w\) 筛到 \(Z_0\) 的尾积满足
\[
 V(n,Z_0)\gg V(n,w)\left(\frac{G(w)}{G(Z_0)}\right)^6
 \quad(w\le Z_0).
\]
每个局部因子的最坏情形为 \(1-6/\ell\)。其相对于 \((1-1/\ell)^6\) 的修正积有统一正下界，仓内已经形式化了连乘的显式版本。因此整个比较的常数与目标和秩无关。[Lean 六根相对尾积](Chen39CofactorDensityScale.lean)

Richert 保留的加权正主项为 \(\gg_\eta X V_0(n,Z_0)V_1(Z_0,Z)\)。除去单项上界 \(\log X\)，得到
\[
\begin{aligned}
\sum_q R_X(q)1_{\mathrm{Clean}(w,p),\ \mathrm{Clean}(w,p+2)}
&\gg_\eta \frac{X}{\log X}\,V(n,Z_0)G(Z_0)\frac{G(Z_0)}{G(Z)}\\
&\gg_\eta X V(n,Z_0)
 \gg_\eta \alpha_Q^6 X V(n,w).
\end{aligned}
\]
第二行用到 \(G(Z_0)\asymp_\kappa\log X\) 和 \(G(Z)\asymp_a\log X\)。物理缩放满足 \(X\le B\le2X\)，所以 \(w\le Z_0\) 对每个符合指数条件的固定秩最终成立，且 \(G(w)\ge2\alpha_Q\log B\ge2\alpha_Q\log X\)。常数在选定右筛参数后固定，只有起始规模可以依赖 \(Q\)。带可容附加模数 \(M\) 时，右侧再除以 \(\varphi(M)\)。

精确左模型的系数 \(m_0\ge c_0\alpha_Q^2\log B\)，所以左主项至少为 \(c'_\eta\alpha_Q^8 B\log B\,V(n,w)\)。用零一右权的上界 \(1\) 并取 \(Y=w\)，已验的相对六根左扣项在同一个 \(B\log B\,V(n,w)\) 上带秩内指数衰减，可以支付 \(\alpha_Q^8\)。平方尾另为幂次小量。逐目标的正主项加上左侧傅里叶能量，就能过渡到幂次例外范围。若再要求 \(q\) 为真陈，则这一条路需要 \(u\) 与 \(5u-8\) 同时为素的新分布输入。[实际右权的左扣项](Chen39CofactorLeftDebit.lean#L19) · [左侧傅里叶能量](../../tools/Chen39SparseAPTransfer.lean#L69)

具体地，秩固定后 \(V(n,w)\gg_Q(\log X)^{-6}\)，扣项后的确定性主项至少为 \(c_QX/(\log X)^5\)。对右权 \(R_X\le1\) 用模 \(1\) 的左残差能量，设傅里叶节省指数为 \(\sigma_Q>0\)，则平方和为 \(O(X^{3-2\sigma_Q})\)。绝对残差超过半个主项的目标至多有 \(O_Q(X^{1-2\sigma_Q}(\log X)^{10})\) 个，可写成 \(O_Q(X^{1-\sigma_Q})\)。其他困难目标的真左卷积仍为正。每个左真陈权最多为 \(\log B\)，因此实际有 \(\gg_Q X/(\log X)^6\) 个不同的 \(q\) 保留同一组真左陈数、真素余因子和高截断 \(P_3\)。若要求新六式的乘积平方自由，再按同一 \(n\) 删除平方尾和共有大素因子，至多删 \(O_Q(X/w+\sqrt X)\) 个候选。原右四式已经平方自由，左两式清至 \(w\)，所以该扣减比计数主项小。左侧的有限卷积和能量接口已验，这里的完整幂次例外结论是纸面组合。[同尺度的六根下界](../../tools/Chen39CofactorCommonDensity.lean#L57) · [扣掉真实左误差后的转移](Chen39CofactorLeftDebit.lean#L93)

## 去掉左约束和加入额外模数时的右上筛

固定 \(7\le y\le w\le Z_0\)。可以在 \(p,p+2\) 上筛 \(7<\ell\le y\)，也可以取 \(y=7\) 只留右权。额外要求 \(d\mid p\)、\(e\mid p+2\)，则 \((d,e)\mid2\)。在本轮的固定模 \(30\) 类内两式都是模 \(30\) 的单位，只需考虑与 \(30\) 互素的平方自由 \(d,e\)。于是它们互素，令 \(D=de\)。反射后这些约束在 \(u\) 上并为模 \(30D\) 的一个类。若该类非约化则真素 \(u\asymp X\) 的贡献为零。对 \(D\) 的素因子使用删孔的筛积，可上界保留原筛要求的和。[反射成单个残数类](../../tools/Chen39LeftUpperAP.lean#L146)

记局部主积为
\[
\mathcal V_y(n;D)=
\prod_{7<\ell\le y,\ \ell\nmid D}(1-\rho_n(\ell)/(\ell-1))
\prod_{y<\ell\le Z_0,\ \ell\nmid D}(1-3/(\ell-1))
\prod_{Z_0<\ell\le Z,\ \ell\nmid D}(1-1/(\ell-1)).
\]
第二块的三个右根在 \(\ell>7\) 时互异且都非零。令 \(\mathcal L(D)=\prod_{\ell\mid D,\ \ell>7}(1-5/(\ell-1))^{-1}\)，删掉这些因子的损失至多为 \(\mathcal L(D)\)。Mertens 区间积给出
\[
\mathcal V_y(n;D)
\ll
\mathcal L(D)V(n,y)\frac{G(y)^4}{G(Z_0)^2G(Z)}
\ll
\mathcal L(D)V(n,w)\frac{G(w)^6}{G(y)^2G(Z_0)^2G(Z)} .
\]
若 \(y=7\)，第一式直接给 \(\mathcal V_7(n;1)\ll (\log X)^{-3}\)。右零一权总量为 \(O(X/(\log X)^4)\)。左两式未筛时，换成六根尺度要保留上式明确写出的因子。

对 \(D\le X^{1/16}\)，小块的上权级别仍取 \(X^{\eta/16}\)。后面的线性上筛只需 \(s>1\)，用级别 \(X^{3/8}\) 就够。二者和标记合计至多 \(X^{7/16+\eta/16}\)，低于 BV 指数 \(9/20\)。令 \(E_D\) 为允许级别的带根数端点余项绝对和。若它大于标记理想真素权大小的 \((\log X)^{-100}\) 倍，就用未筛通量直接支付。其余标记正常做线性上筛。两类合并的逐标记上界为
\[
\frac{C X\mathcal V_y(n;D)}{\varphi(30D)\log X}
+ C(\log X)^{99}E_D .
\]
固定合成模数的 \((d,e)\) 和两筛块分解重数由固定次幂的除数函数控制。因此加权 Cauchy–Schwarz 和端点 BV 可以把这一族余项压到任意对数幂。这个上界只加了除法标记。另乘同一个 \(u\) 的真素或真陈权时，需要为新权建立约化类主项。
