# 强制五分支的真陈左端与幂次例外

令 \(n\in\mathrm{ChenPowerRows.window}(X)\) 且 \(n\equiv1,4\pmod5\)。存在固定的 \(\sigma,\beta>0\)，使得对每个充分大的 \(X\)，除了 \(O(X^{1-\sigma})\) 个这样的 \(n\)，都能在原物理盒中写成
\[
 n=p+q,\qquad \mathrm{IsChen}(p),\qquad q+8=5u,\quad u\ \text{为素},\qquad
 \Omega(q+6)\le3.
\]
四锚 \(p,p+2,q,q+2\) 的素因子都大于 \(X^\beta\)，且六式全积可取平方自由。右端仍需 \(q\) 真陈以及 \(\Omega(q+6)\le2\) 才能满足冻结命题。纸面推导使用已核验的左块、六根整数加权扣项及外部线性筛。

## 同一个右权

记 \(N=\lfloor3X/5\rfloor,\ B=3N,\ L=\log B,\ \alpha=\mathrm{rankAlpha}(Q)\)，以 \(w=\mathrm{smallCut}(B,Q)=\lfloor B^{2\alpha}\rfloor\) 为统一截断。按左块定理先取足够大的固定秩 \(Q\)，并令 \(z=X^{23/200}\)。右权 \(R_X(q)\) 在以下条件满足时为 \(\log u\)，其余点为零。
\[
 \begin{gathered}
 u\in(\lfloor X/6\rfloor,\lfloor7X/40\rfloor],\quad u\ \text{为素},\quad
 u\equiv11\bmod30,\quad q=5u-8,\\
 q,q+2\ \text{无素因子}\le w,\quad
 q+6\ \text{无素因子}<z,\quad \Omega(q+6)\le3,\\
 q(q+2)(q+6)(q+8)\ \text{平方自由}.
 \end{gathered}
\]
右权在 \(n\) 之前固定。它支撑于 \((N,2N]\)，且 \(0\le R_X\le L\)。若 \(n\) 在原窗，则对整个 \(u\) 区间均有 \(p=n-q\in(N,2N]\)。在 \(2,3,5\) 处两条硬行由 \(u\equiv11\bmod30\) 自动通过四锚条件。模 \(7\) 的六个约化类中至多有五个伴随式禁类，故对每个 \(n\) 选一个单位类用来支付下界。换成 \(q\) 相当于选定模 \(1050\) 的一个子类。全卷积直接取模 \(1\)，选子类只发生在行内证明下界时。 [窗与 CRT](Chen39CofactorPrimeSieve.lean#L17) · [真素右库存的外部线性筛](Chen39CofactorRichert.md#L10)

## 左主项保持同一个六根密度

\(m_L(p)=m_0\,1_{\{N<p\le2N,\ \mathrm{Clean}(w,p),\ \mathrm{Clean}(w,p+2)\}}\)，其中 \(m_0\ge c_0\alpha^2 L\)。逐目标真正计算的是
\[
 (m_L*R_X)(n)
 =m_0\!\sum_{\substack{q,\ p=n-q\in(N,2N]\\\mathrm{Clean}(w,p),\ \mathrm{Clean}(w,p+2)}}R_X(q).
\]
这正是原 Richert 五个低截断伴随式的筛后右质量。把原证明中的 \(z_0\) 换成 \(w\)。只需 \(4128\alpha<1/200\)，则低筛除数至多 \(w^{2064}\ll X^{1/200}\)，与高筛合并仍落在 \(X^{93/200}\) 的既核误差预算。取固定的 \(a=23/200,\ b=17/50,\ \theta=23/50\) 与同样的分区。所有数值余量及低尾比例保持原值。\((m_L*R_X)(n)\) 计数只要求右四式全积平方自由，因此原 Richert 中剔除六式全积非平方自由的损失界可以照用。 [点态 Richert 余量](Chen39CofactorRichert.lean#L54) · [精确模型卷积](Chen39CofactorLeftModel.lean#L32)

对 \(\ell>7\)，在 \(q\) 坐标下记 \(k_\ell\) 为 \(\{0,-2,-6,-8,n,n+2\}\) 作为集合的基数。仿射换元 \(q=5u-8\) 把 \(u=0\) 送到 \(q=-8\)。因而真素 \(u\) 的单位类条件下实际五根数恰等于 \(k_\ell-1\)，允许五根相撞或与 \(-8\) 相撞。故
\[
 V_0(n,w)
 =\prod_{7<\ell\le w}\left(1-\frac{k_\ell-1}{\ell-1}\right)
 =V_6(n,w)\prod_{7<\ell\le w}(1-1/\ell)^{-1},
 \qquad V_6(n,w)=\mathrm{density}(\mathrm{rightRoots}(n),w).
\]
第一次低截断之后的大筛只筛 \(q+6\)，其积 \(V_1=\prod_{w<\ell<z}(1-1/(\ell-1))\asymp\log w/\log X\)。低筛的正净项相对 \(V_0V_1\) 有绝对余量，故真正物理主项满足
\[
 (m_L*R_X)(n)\gg m_0\,X V_6(n,w)\frac{(\log w)^2}{\log X}
 \gg c_0\alpha^4 X L^2 V_6(n,w).
\]
这里 \(\log w\asymp\alpha L\)，最后的常数可对固定够大的 \(Q\) 取统一，充分大 \(X\) 的阈值可依赖 \(Q\)。同时 \(V_6(n,w)\gg 1/\log^6 w\)，因为逐素数 \(k_\ell\le6\)，和 \((1-1/\ell)^6\) 比较的误差是可乘收敛的 \(O(\ell^{-2})\)。因此主项至少 \(c_Q X/L^4\)。 [Lean 条件密度乘积](Chen39CofactorLeftModel.lean#L155) · [六根密度](../../tools/QuantRowsToJoint39FourMoment.lean#L235) · [左截断与秩](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L35873)

## 原有相对扣项支付同一个右权

令 \(A_n=\{p=n-q\in(N,2N]:R_X(q)>0\}\)，以及 \(A_n(y)\) 为其中 \(p,p+2\) 都在 \(y\) 处清洁的切片。每个 \(q\in\mathrm{supp}(R_X)\) 在 \(7<\ell\le w\) 处避开四个右根。第四个根来自 \(q+8\)，由 \(q+8=5u\)、\(u\asymp X\) 真素支付。故对每个 \(y\le w\)，\(A_n(y)\) 是 \(\mathrm{sifted}(\mathrm{leftRoots}(n),y,[0,B])\) 的子集。反射保留密度 \(V_6(n,w)\)。使用 \(\mathrm{relative\_debit\_six}(2)\) 取 \(Y=w\) 与 \(\zeta=\alpha/2\)。又因 \(R_X\le L\)，模型点态扣项中非平方部分总计至多
\[
 C'\,C^3\bigl(\delta+18\,2^{-Q}\bigr)(\alpha/2)^{-D}
      B L^2 V_6(n,w).
\]
其中 \(C\) 至多为 \(Q\) 的固定次幂，\(\delta\) 指数衰减。选择固定 \(Q\) 够大，前面的系数小于主项系数的一小部分。另一个平方项由原 \(\mathrm{squares\_total}\) 和 \(\mathrm{z\_min}\) 给出 \(O(B L^2/B^{1/16})\)，一致小于主项。这个上界适用于任意物理子集，不要求真陈右权支配 \(R_X\)。 [相对六根扣项](../../tools/QuantRowsToJoint39Debit.lean#L20) · [模型平方尾](../../tools/QuantRowsToJoint39DebitBudget.lean#L148)

## 用左傅里叶误差推出例外界

对任意非负 \(R_X\) 可直接把 canonical 的单边点态不等式沿同一条线加权求和，因而 \((\nu_L*R_X)(n)\ge(m_L*R_X)(n)+(u_L*R_X)(n)-(v_L*R_X)(n)\)。已核验的 \(\mathrm{canonical\_row\_error\_energy}\) 允许任意物理支撑且 \(|R_X|\le L\) 的右权。取模 \(1\)，得到 \(\sum_n |(u_L*R_X)(n)|^2\le N^{3-2\varsigma}L^2\)，其中 \(\varsigma=\mathrm{savingExponent}(\alpha)>0\)。以主项尺度的一小部分 \(c_Q N/L^4\) 为阈值，例外至多 \(O_Q(N^{1-2\varsigma} L^{10})=O_Q(N^{1-\varsigma})\)。余下目标均有 \((\nu_L*R_X)(n)\gg_Q X/L^4\)，从正质量提取真陈左端。 [单边点态卷积桥](Chen39CofactorLeftModel.lean#L51) · [现有左傅里叶能量](../../tools/Chen39SparseAPTransfer.lean#L69)

若还要六式全积平方自由，对保留下来的真陈 \(p\)，有重复素因子的 \(p+2\) 只能为素数平方，共 \(O(\sqrt X)\) 个 \(p\)。跨左右的一次碰撞素数 \(\ell>w\) 整除一个固定的 \(n+s\)，其中 \(s\) 取有限个小移位，故每个 \(s\) 只有 \(O_\alpha(1)\) 个这样的 \(\ell\)，每个至多删 \(O(X/\ell+1)\) 个候选。小素数 \(5\) 只出现在 \(q+8\)，且左行避开 \(5\)。总计剔除 \(O_\alpha(X/w+\sqrt X)\) 个候选，乘至多 \(L^2\) 的权是 \(o(X/L^4)\)。最后 \(w\ge X^\beta\) 对某个固定 \(\beta>0\) 最终成立，例如取 \(\beta=\alpha/2\)。
