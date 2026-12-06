# 用真实右库的分层质量生成参考

记 $L=\log X$。取冻结目标窗及一个固定小轮，右区间取 $(5X/6,7X/8]$，或取 $[Q,2Q]$、$Q=X^\kappa$、$.9707<\kappa<1$。两种选择都使物理左端与 $X$ 同阶。将右区间预先分为互不相交的区间 $J_j$，长度在 $[X^\kappa,2X^\kappa]$。同一个 $D$ 可以是任意 $30\mid D\le L^{B}$，$B$ 固定。令 $C(p)$ 为覆盖这些物理左端的真粗陈指标，左两式粗度可取 $X^{.07}$，以下记为 $X^\gamma$。真实右权 $f$ 满足 $0\le f\le1$，只支持 $q,q+6$ 均真陈的右点，允许任意稀疏和不均匀。

## 只固定实际格质量

将每格定义为 $J_j\cap(b\bmod D)$，格质量 $m_{j,b}=\sum_{q\in J_j,\ q\equiv b(D)}f(q)$，总质量 $m=\sum m_{j,b}$。该格的 $\sigma_{j,b}$ 取窗口内四个右式 $q,q+2,q+6,q+8$ 同时通过 $T=X^\xi$ 粗筛的均匀概率，筛素数只取 $\ell\nmid D$。因 $30\mid D$，这里轮外素数至少为 7。记
$$
 P f=\sum_{j,b}m_{j,b}\sigma_{j,b},\qquad e=f-Pf,\qquad
 m(v)=\sum_{\substack{j,b\\((v-b)(v-b+2),D)=1}}m_{j,b}.
$$
参数 $\xi,\gamma>0$ 取固定充分小。各实际格都可有任意权重，包括零。可用权重只须支持真实双陈，不须通过参考的粗筛。被删轮素数处也允许右伴随存在实际短因子。

**结论。** 对任一目标集 $\mathcal U$，设 $m_*=\inf_{n\in\mathcal U}m(n\bmod D)>0$。若对某固定 $d>0$ 有
$$
 \mathcal J(C,e):=\int_{\mathbb T}|\widehat C(\alpha)|^2|\widehat e(\alpha)|^2\,d\alpha
 \ll m_*^2X^{1-d}/L^4,
$$
则除 $O(X^{1-d})$ 个目标外，每个 $n\in\mathcal U$ 有 $\gg m(n\bmod D)/L^2$ 的真实见证总权。因为 $f\le1$，这也是不同真右端的下界。实有号版本是同一个和 $\sum_h A_C(h)A_e(h)$，其中 $A_g(h)=\sum_qg(q)g(q+h)$。全窗若满足本条件，即有冻结题的幂次例外。

参考的物理下界为
$$
 (C*\sigma_{j,b})(n)\gg \frac{D}{\varphi_2(D)L^2}
 \quad\text{当 }\big((n-b)(n-b+2),D\big)=1 .
$$
它由已有六根 Wu 短窗账得到。把左区间在 $X^{.9707}$ 的尺度分完整子段，舍掉的长度是 $o(|J_j|)$。把总模基轮换为 $D$，只从自由筛积删去其素因子，并使用原全模均值以保留其中的素数幂。由于 $D\le L^B$，高端总模预留的固定幂余量可支付该轮。前向与反向都在单位类计数，低主项乘同一个 $\prod_{\ell\le T,\,\ell\nmid D}(\ell-\nu_\ell(n))/(\ell-2)$，其中 $\nu_\ell(n)\le6$ 是左两根及右四根的并数。逐素有
$$
 \frac{\ell-6}{\ell-2}\bigg/(1-4/\ell)
 =1-\frac{8}{(\ell-2)(\ell-4)} ,
$$
全积离零有绝对界。故左真点数量 $\gg |J_j|V_4(T)/(\varphi_2(D)L^2)$，$V_4(T)=\prod_{\ell\le T,\,\ell\nmid D}(1-4/\ell)$。格参考整数主量 $\asymp |J_j|V_4(T)/D$，四根整数上下筛的模支撑 $T^{O(1)}$ 在窗长以下有固定幂余量。两式结合即得所示下界，常数在 $D\le L^B$ 统一。对不兼容格，$D<X^\gamma$，其左真卷积为零。汇总得 $C*Pf(n)\gg m(n\bmod D)/L^2$，再以 Parseval 在坏目标上支付差值平方。 [六根短窗账与相对主量](../Chen39ShortRightFourierCriterion.md#短窗参考质量的六根下筛) · [全模短均值](../fast-sol/Chen39WuUniformModuli.md)

残差在每个 $a/D$ 精确消零。各格质量相等且格宽 $O(X^\kappa)$，所以在 $|\alpha-a/D|\le X^{-1+\tau}$ 上有 $|\widehat e(\alpha)|\ll m X^{-(1-\kappa-\tau)}$。因此这些弧内能量无条件至多 $O(m^2 X^{1-2(1-\kappa-\tau)}/L^2)$。若 $m_*/m$ 至少为固定负对数幂，取 $0<\tau<1-\kappa$，只需检验弧外能量。若某行的兼容质量远较小，可单独取 $f$ 在相容右格的限制，按该行自己的总质量归一。

## 严格放宽全局比较的例子

在原模 30 右类 11 上，取一个原右窗且令 $D=30$，便得到原来的全局有号充分条件。以下在同一右类上从满足旧全频检验的真实母库构造一个实际加权子库，在原目标行各处仍适用上面的分层判据，旧全局有号比较却失败。

取一枚不除基础轮的固定素数 $\ell\ge11$。原全局参考 $\sigma_0$ 的每个模 $\ell$ 容许类都有 $\gg_\ell1$ 质量。选两容许类 $b_1,b_2$，差不为 $0,\pm2$。把真实母库的两个剩余类分别保留，第二个类的真点乘固定充分小的正常数。设加权真库为 $f$，总质量仍为原库固定比例。对每个目标余类，至少一个右类与两条左式相容，且该类占固定正比例。乘一个剩余类的指示等于对原 Fourier 残差作有限平移平均。将参考在各类的质量修正为实际质量，只再花一次旧的全频误差。因此新残差仍有相对幂省，且 $D$ 只多乘 $\ell$。如需指标库，可在第二类按该固定比例独立抽取。Bernstein 加多项式大小频率网格把抽样的全频误差限于 $O(\sqrt{mL})$，在原库具有正幂大小时仍给幂省。

另一方面，$\sigma_0$ 在每个 $a/\ell$、$1\le a<\ell$ 的幅值均 $\le1-c_\ell$，因至少两类保持固定正质量。真权主要在 $b_1$，使 $|\widehat f(a/\ell)-m\widehat\sigma_0(a/\ell)|\gg_\ell m$ 同时成立。$C$ 在模 $\ell$ 上空缺 $0,-2$，且 $\sum_p C(p)\gg X/L^2$，有限 Parseval 迫使至少一个非零 $a/\ell$ 有 $|\widehat C(a/\ell)|\gg_\ell X/L^2$。两 Fourier 多项式的导数分别 $\ll mX$ 及 $\ll X^2/L^2$，故在宽 $\gg_\ell 1/X$ 的一小段两项同时保持量级。旧全局中心化的 $\mathcal J(C,f-m\sigma_0)\gg_\ell m^2X/L^4$，无幂省。这里的母库供给仍是假设，分离的是两个真实库检验的强弱。 [旧全频及全局有号比较](../Chen39SignedLagFourierAudit.md#单个有号充分条件)

## 稀疏规模

线性映射 $P$ 对每个真点只附一份固定格参考。对指标母库独立以概率 $s$ 保留，并记新指标为 $f_s$，方差恒等给
$$
 \mathbb E\mathcal J(C,f_s-Pf_s)
 \le s^2\mathcal J(C,f-Pf)+4s m\|C\|_2^2 .
$$
每个卷积列 $C*(\delta_q-\sigma_{\mathrm{格}(q)})$ 的平方范数至多 $4\|C\|_2^2$。若原库的 $m_*/m$ 有固定负对数幂下界，只要期望实取数 $s m=X^\eta$ 对任一固定 $\eta>0$ 可行，Chernoff 同时保住全部 $D$ 个相容质量，且存在一个实取库保留任意较小的例外幂次 $d'<\min(d,\eta)$。因此分层条件无需近线性的真右库。所有这些结论均以真实差六母库的相应相关输入为条件。


## 只检查左谱选出的次线性频率清单

若 $m\ge X^\eta$（任给固定 $\eta>0$），并在所要覆盖的行有 $m_*/m\gg L^{-A}$，可将输入缩成一份有限清单。取长度 $N\asymp X$ 的整数循环群，足以避免物理和式绕回。左函数 $\theta=L^2C$ 的 Fourier 用 $N^{-1}$ 归一，右概率 $\mu=f/m,\ \sigma=Pf/m$ 的 Fourier 用直接求和。记 $\rho=\min(\eta,\kappa)>0$。有
$$
 \sum_{\alpha\bmod N}|\widehat\mu(\alpha)-\widehat\sigma(\alpha)|^2
 \ll X^{1-\rho+o(1)}.
$$
确实，$\|\mu\|_\infty\le1/m$，每份参考的点质量 $\ll D L^4/X^\kappa$，故 $\|\sigma\|_\infty$ 同样受此界，再用 Parseval。真粗陈指标被左两根 Selberg 延拓权主控，故对每个固定 $p>2$，$\sum_\alpha|\widehat\theta(\alpha)|^p\ll_p1$。 [Green–Tao 命题 3.1、4.2](https://arxiv.org/pdf/math/0405581#page=12)

给定 $0<\epsilon<\rho/2$，取 $\beta=(1-\rho)/2+\epsilon/4$，记 $S_\beta=\{\alpha:|\widehat\theta(\alpha)|>X^{-\beta}\}$。取 $p>2$ 足够接近 2，则 $|S_\beta|\ll X^{1-\rho+\epsilon}$。在 $S_\beta$ 外，两式直接给归一差卷积能量 $\ll X^{-\epsilon/2+o(1)}$。在 $S_\beta$ 上，只须检验
$$
 |\widehat\mu(\alpha)-\widehat\sigma(\alpha)|\le X^{-\zeta}
$$
对某固定 $\zeta>0$，因为本段能量 $\ll X^{-2\zeta+\beta(p-2)}$，可再把 $p-2$ 取小。上一节 $a/D$ 周围的自动误差弧可从清单删去。故仍可得到幂次例外。清单依实际左谱移动，只有 $O(X^{1-\rho+\epsilon})$ 项。对同窗同类的真实右点选取 $[0,1]$ 权时，清单上的未归一差值及各行兼容质量都是这些点权的线性形式。

## 真右库的覆盖下界进入移动短窗

固定一个 $b\bmod1050$，$b\equiv4\bmod6$。给定 $X$ 后先选真实右库 $F=F_X\subset[1,X]$，每点 $q,q+6$ 都是真陈，且 $( (b-q)(b-q+2),1050)=1$。记 $m=|F|\ge1$，

$$
 E(F)=\frac1{m^2}\sum_{q\ne q'\in F}\mathfrak b(q-q'),\qquad
 \mathfrak b(h)=\prod_{\ell\ge17,\ \ell\mid h(h-2)(h+2)}(1-1/\ell)^{-2}.
$$

任一长度 $H\ge c_0X^{.97018}$ 的冻结子窗中，该行至少有 $\gg Hm/(L^2+mE(F))$ 个不同目标以 $F$ 中右端真表示。指定 $H\ge c_0X^{.954}$ 时，至多剔除 $O_A(X/L^A)$ 个整数起点，同一结论成立。常数统一于窗口位置和 $F$。若预先为全部 175 行各给一份相容 $F_b$，可共用一组坏起点。 [逐窗真陈与新的平均分布](真实和集-Sol-短窗素积幅层.md) · [原全窗差值条件](真实和集-Sol-20261205详录.md#覆盖下界)

确实，逐个 $q$ 将目标窗平移到其实际左窗。由于 $q\le X$，左端总体仍在固定正比例窗内。平均结论下每枚 $q$ 的坏起点数为 $O_A(X/L^A)$。双计数后，出现超过 $m/2$ 枚坏 $q$ 的起点数仍是同阶，指数没有随库基数损失。在一个给定好窗，令 $R(n)$ 数真右 $q\in F$ 且左端真陈、伴随有已得固定幂粗度的实际见证。至少半数右端各提供 $\gg H/L^2$ 个，得到 $\sum_nR(n)\gg Hm/L^2$；逐窗版本则每枚均有这一下界。对角费用由两根上筛给 $O(Hm/L^2)$。固定两枚不同右端的四根交集费至多为 $O(H\mathfrak b(q-q')/L^4)$，同位碰根因子如上。相容性强制两右端均模 6 余 5，差既非零也非 $\pm2$。端点误差逐对有幂省，和库基数相乘后仍吸收。故 $\sum R(n)^2\ll Hm/L^2+Hm^2E(F)/L^4$，Cauchy 给出结论。

例如在真短库存 $F\subset[1,Y]$ 的同一 A/B 支，若 $m\gg Y(1+\log\log Y)/\log^4Y$，由四根进程上筛的差值平均已得 $E(F)\ll1$。此时若同时 $m\gg L^2$，好短窗就各有正比例的真目标。这个输入只用实际右库存的基数；从现有定理得到上述增长的真右库存仍开放。 [真实 A/B 短库存的容量及碰根平均](../fast-sol/Chen39ExclusiveShortRight.md#对全部短右端平均碰根损失)
