# 39ed 原窗的四轮联合下尾

设 \(W_X=\{n:X+\lfloor X/2\rfloor<n\le2X,\ n\equiv4\bmod6\}\)，右端取 \(J_X=(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]\)。在每个实际蔡氏剪裁库存 \(Q_r(X,Z)\) 中，\(q\equiv r\bmod1050\) 且 \(q\) 已是真陈素数。沿用原库存的四个轮类 \(r=11,311,347,647\)。它们覆盖全部 \(W_X\) 的目标同余类，同时满足库存所需的 \(q\bmod150=11\) 或 47。各轮库互不相交。前两轮的 \(q+8\) 无因子 5，后两轮的 \(q+8\) 恰含一次 5。\(n\equiv1,4\bmod5\) 时，兼容轮只能选后两轮，因为前两轮使 \(n-q\) 或 \(n-q+2\) 整除 5。[原库存选轮](Chen39TrueChenShiftTransfer.lean#L51) · [实际轮类与支撑](Chen39JointRightWheel.lean)

## 归一单位与平均下尾

用 \(t=q+6,\ h=q+8\) 定义联合权
\[
 J(q)=\Lambda(t)
 \begin{cases}
   \log h\,\Lambda(h/5),&5\mid h,\\
   \Lambda_2(h),&5\nmid h .
 \end{cases}
\]
库存保留整个右乘积的平方自由性，所以 \(J(q)>0\) 给出同一个 \(q\) 的 \(t\) 真素和 \(\Omega(h)\le2\)。对 \(X\ge120\)，在 \(J_X\) 内有 \(0\le J(q)\le2\log^3X\)。取 \(B_r(q)=\mathbf1_{Q_r}(q)J(q)/(2\log^3X)\)，这是四个固定的、取值在 \([0,1]\) 的右序列。困难轮每个正权点同时给出 \(u=(q+8)/5,\ 5u-8,\ 5u-2\) 三个真素数，且 \(5u-6=q+2\) 已至多有两个素因子。[首尾几何、权重和困难轮的仿射形式](Chen39JointRightWheel.lean)

取 \(Z=\lfloor X^\kappa\rfloor\)、\(Y=\lfloor X^\theta\rfloor\)，其中 \(0<\kappa\le1,\ \theta>0\)。令 \(V_6(n,Z)=\mathrm{density}(\mathrm{rightRoots}(n),Z)\)，\(H_n=XV_6(n,Z)\)。它保留移动 \(n\) 的真实碰根，满足统一下界 \(H_n\gg_\kappa X/(1+\log X)^6\)。选一个对所有目标公用的左下筛 \(w\)，除数界 \(D^2\le X\)，在 \(1\le d\le D\) 有 \(|w_d|\le1\)，非零权的 \(d\) 平方自由。对每个 \(m\)，要求 \(\sum_{d\mid m(m+2),\,1\le d\le D}w_d\) 不超过 \(m,m+2\) 同为 \(Z\)-粗的指示函数。设 \(L_r(n)\) 为此左下筛与 \(B_r\) 的物理卷积按既约分母分组后，分母 \(\le Y\) 的实部。全频率实部等于实际的加权左下筛和，因而被同点真右与左粗对的个数所界。[左下筛定义和频率恒等](../Chen39FareyPhysical.lean) · [加权物理和](Chen39JointRightWheel.lean)

**WheelLowerTail κ θ** 的剩余输入是常数 \(a,\sigma,C>0\)。每个充分大的 \(X\) 可以选择上述同一个左筛，对每个 \(n\in W_X\) 选一个兼容轮 \(r(n)\)，并满足
\[
 \sum_{n\in W_X}
      \left(3a-\frac{L_{r(n)}(n)}{H_n}\right)_+^2
      \le C X^{1-\sigma}.
\]
选择可以看低分母值。四个右序列和左筛必须在选择前固定。条件是无量纲均方。用归一序列 \(B_r\) 写成原始亏损，充分条件是 \(\sum_n(3aH_n-L_{r(n)}(n))_+^2=O(X^{3-\sigma}/(1+\log X)^{12})\)。若右序列直接用 \(J\)，对应的主项单位是 \(H_n\log^3X\)，原始亏损均方的充分误差单位为 \(X^{3-\sigma}/(1+\log X)^6\)。[条件及量词](Chen39JointRightWheelTail.lean)

对上述无量纲亏损用平方和上界，删掉至多 \(C a^{-2}X^{1-\sigma}\) 个目标，余下 \(L_{r(n)}(n)>2aH_n\)。已证的分母 \(>Y\) 误差引理在阈值 \(aA X/(1+\log X)^6\) 下对每个 \(B_r\) 给出 \(O(X^{1-\theta})\) 个目标，其中 \(A\) 是统一密度下界常数。先合并四轮的例外再看每个目标的所选轮。余下目标至少有 \(aH_n\) 个同点真右端接左粗对。已有真陈左端转移另损 \(O(X^{1-\rho})\) 个目标，最终例外为 \(O(X^{1-\min(\sigma,\theta,\rho)})\)。**frozen_of_wheel_lower_tail** 的结论是官题原窗的 **FrozenRightBound**，输入仍是上面的低分母均方。[已证高分母误差](../Chen39FareyExceptional.lean#L62) · [真陈左端转移](../Chen39TrueRightRoughTransfer.lean#L33) · [原命题的 Lean 推导](Chen39JointRightWheelTail.lean#L124)

困难目标在 \(W_X\) 中占正密度。若该条件成立，每个充分大的 \(X\) 可取一个未落入两类例外的困难目标。其所选轮的实际左下筛和至少为 \(aH_n\)，且每点贡献至多 1。这会在轮 347 或 647 的同一物理窗中给出 \(\gg_\kappa X/(1+\log X)^6\) 个不同的 \(u\)，其 \(u,5u-8,5u-2\) 同时真素。这也说明仅用现有的单素行结算无法得到所需的下尾。

## 蔡氏原评分加入联合条件后的尺度

记 \(\vartheta(t)=\mathbf1_{t\ \mathrm{prime}}\log t\)。十一因子以上尾项与六标修正 \(U_6(t)\) 都在乘以 \(\vartheta(t)\) 后逐点归零。原评分 \(W(q)\) 可以乘非负门控 \(\vartheta(t)\mathbf1_{\Omega(h)\le2}\)。原评分下界转移到带门控的总和时，需要同点加权分布。在 \(X=96397,n=144796\) 的轮 347 上，右端 \(81197,84347\) 都有真陈左端，且两点均得原评分 4。前者的 \(t\) 真素而 \(h\) 超过两个因子，后者的 \(t\) 合数而 \(h\) 为 \(P_2\)，两个正边际的交集为空。[零式、门控和两点反例](Chen39CaiPrimeCoupling.lean)

在实际蔡氏参数 \(\kappa=4\cdot10^{-17}\) 下，用 \(h=rs\) 的同一真素 \(s\) 作母变量，三份 Rosser 上筛同时保留 \(q,q+2,t\)。固定 \(r\) 后的最大模数为 \(1050X^{.225+10^{-13}}\)，在实际母长 \(X/r\) 的 \(0.49995\) 次幂以下。加权 BV 控制同一行误差，再对 \(r\) 求和。原共同尺度 \(\mathcal M\) 上，真 \(t\) 且 \(h\) 为 \(P_2\) 的同点数逐目标、逐兼容轮少于 \(10^{-12}\mathcal M\)，困难轮少于 \(8\cdot10^{-15}\mathcal M\)。归一门控 \(\vartheta(t)/\log X\) 后，原得分至多 \(4\cdot10^{-12}\mathcal M\log X\)。局部恒等式 \((1-1/\ell)(1-(\nu_\ell-1)/(\ell-1))=1-\nu_\ell/\ell\) 与 Mertens 给 \(\mathcal M/(XV_6(n,Z))\asymp\kappa^3\)。因此这里排除把原 \(0.0083\) 系数原值带入门控，仍允许更小的正下界。联合上筛为纸面解析证明，有限支撑和有理预算通过 Lean。[逐行余项与共同尺度](Chen39CaiPrimeCoupling.md#L52)

同一上界也约束四轮均方允许的常数。Mertens 及 \(|J_X|/X\to1/24\) 给出一致极限
\[
 \frac{\mathcal M/H_n}{\kappa^3}\longrightarrow
 \frac{4e^{3\gamma}(8/35)}{24\varphi(1050)(.475-10^{-12})\,.025}<1.
\]
这里 \(8/35=\prod_{\ell\le7}(1-1/\ell)\)，用 \(e^\gamma<3\) 即可证最后的不等式。故充分大 \(X\) 时，困难目标所选轮的全频率实部至多 \(8\cdot10^{-15}\kappa^3H_n<10^{-63}H_n\)。给定任何 \(a\ge10^{-63}\)，在高分母的 \(O(X^{1-\theta})\) 个例外之外，所选轮有 \(L_{r(n)}(n)\le 2aH_n\)。困难目标有 \(X/30+O(1)\) 个，所以上式的无量纲亏损平方和在该 \(a\) 下至少为 \(a^2(X/30-o(X))\)。固定蔡氏参数的 **WheelLowerTail** 若成立，其见证 \(a\) 必须小于 \(10^{-63}\)。[归一常数和乘积](Chen39P11QuotientOmega.md#L91) · [高分母例外一致性](../Chen39FareyExceptional.lean#L62)

## 实际 Möbius 双线性范围

对平方自由 \(m>1\)，设 \(H_j(m)=\sum_{d\mid m}\mu(d)(\tfrac12\log m-\log d)_+^j\)。Lean 已核验 \(\Lambda(m)=(1-\mu(m))H_1(m)\) 及 \(\Lambda_2(m)=\log m\,\Lambda(m)+(1+\mu(m))H_2(m)\)，并有两支联合展开。短除数折叠保留同一个 \(q\) 的外层符号。两短模数的乘积仍可达 \(X\)，且带符号项需要同一实际右库的估计。[折叠和联合权的 Lean 证明](Chen39PrimeJointMobius.lean#L109)

在原长除数展开中，令 \(g=\mathrm{stripFive}(q+8)\)。选择两个互补真素标签 \(a\mid t,\ b\mid g\) 都落在 \([X^{.10},X^{.10005}]\) 时，原除数均 \(>X^{.8998}\)，以同点的 \(q+2=rs\) 的真素 \(s\) 作母变量，实际 BV 给出该子块绝对费用 \(<0.000027\mathcal M\log^jX\)。困难轮取 \(j=2\) 对应未加 \(\log h\) 的 \(\Lambda(t)\Lambda(g)\)，普通轮取 \(j=3\)。若 \(a=1\)，窄化 \(b\) 带到 \([X^{.10},X^{.1000001}]\) 可付 \(0.000023\mathcal M\log^jX\)。困难轮的真素对在完整一阶长权中位于 \((a,b)=(1,1)\) 行。该行含同尺度的实际混合符号项，且两个可支付子块均与它不交。[固定标签的分布和长端](Chen39PrimeJointMobius.md#L30)

官仓单素进程误差和移位短除数矩可以支付一枚真素母变量的分布。裸差六的条件主项还需其比值误差假设，并且只针对两个真素。Lichtman 的固定移位估计给裸 \(\sum_{p\le X}\mu(p+2)\) 的对数节省，其典型项所需的亚指数因子在这里的固定幂粗库存上逐点缺失。剩下的低分母平均需要同轮同点的三枚仿射真素及其余筛条件。该联合下尾尚未建立。[官仓接口审计](Chen39CaiPrimeCoupling.md#L103) · [Lichtman 定理与典型条件](https://arxiv.org/html/2611.28392v1)
