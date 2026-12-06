# 39ed 的 \(T\equiv4\pmod {30}\) 支路

令 \(N_0=\lfloor3X/5\rfloor\)、\(N=\lfloor N_0/5\rfloor\) 和 \(S=(T+1)/5\)。对原窗口 \(X+\lfloor X/2\rfloor<T\le2X\) 的 \(T\equiv4\pmod {30}\)，有 \(S\equiv1\pmod6\)、\(5N\le2S\le7N\)。取
\[
u=S-v,\qquad p=5v-2,\qquad q=5u+1.
\]
这保留整数方程 \(q+5v=T+2\)。实际右陈素数是 \(q\)，左归一陈素数是 \(v\)。下文给出同一个 \(q\) 的纸面计数 \(\gg X/(1+\log X)^7\)，每尺度有同一个 \(O(X^{1-\rho})\) 的原目标例外集，并可要求原六式全积平方自由。Lean 状态按各模块的实际编译记录。

## 物理取值与两个 Fourier 阵列

左 \(v\) 用官仓原 canonical block \(I=(N,2N]\)。右原素数 \(q\) 用原 canonical block \(I'=(M,2M]\)、\(M=5N+1\)，限制原物理余类 \(q\equiv1\pmod5\) 后恰为 \(q=5u+1\)、\(u\in I\)。若 \(F\) 是右侧真权、主模型、余项或扣减之一，则向归一振幅拉回为 \(F^\#(u)=F(5u+1)\)。其带权 Fourier 变换为
\[
 \sum_{u\in I} F^\#(u)e(-u\xi)
 =e(\xi/5)\sum_{q\in I',\,q\equiv1\ (5)} F(q)e(-q\xi/5).
\]
右端的余类 Fourier 估计用已验 AP mask。单类傅里叶展开的绝对系数和为一，故右侧不损失常数。另一种直接表述是把左权推送到 \(5v\) 并在非 \(5\) 倍点置零，此时频率变为 \(5\xi\)。 [实际物理缩放和 Fourier](Chen39FiveDilatedFourier.lean)

映回 \(p,q\in(N_0,2N_0]\) 时可删 \(v=N+1\) 和 \(u=2N\) 两条边界，各自至多一项。其他点以 \(v>N+1\) 保证 \(5v-2>N_0\)，以 \(N<u<2N\) 保证 \(N_0<5u+1\le2N_0\)。右区间在原尺度的真实性来自 canonical \(q\) 的真支撑。

## 七个实际式的轮与矩

七式依次为
\[
  v,\quad v+2,\quad 5v-2,\quad 5u+1,\quad5u+3,\quad5u+7,\quad5u+9 .
\]
轮模 210 在 \(v\equiv5\pmod6\) 上选 \(v\not\equiv0,3\pmod5\)，此时 \(q\equiv11\pmod{30}\)，\(p\equiv23\pmod{30}\)。模 7，左可取 \(v\in\{1,2,3,4\}\) 且右可取 \(q\in\{2,3,4\}\)。\(5v+q\) 覆盖全部七个剩余类。其余素数 \(\ell>7\)，令 \(s=5S+1\)，在 \(v\) 坐标的禁根为
\[
 0,\ -2,\ 2/5,\ s/5,\ (s+2)/5,\ (s+6)/5,\ (s+8)/5.
\]
所有分母在该局部域可逆，且根数 \(\rho_\ell\le7\) 允许按实际重合减少。写 \(V_S(t)=\prod_{7<\ell\le t}(1-\rho_\ell/\ell)\)。这个真正的 Euler 积一致 \(\gg(1+\log(t+1))^{-7}\)，因为逐素 \(-\log(1-\rho_\ell/\ell)\le7/\ell+O(\ell^{-2})\)。轮行物理长度 \(\gg N\)，已经验证的八根 Brun 下筛和仿射上筛都可直接用于至多七根。 [八根基本筛](ChenEightSieve39.lean)

令 \(B_R=3M\)、\(w_R=\texttt{smallCut}(B_R,Q)\)，左 \(B_L=3N\)、\(w_L=\texttt{smallCut}(B_L,Q)\)。锚点 \(w_L\le w_R\le\lfloor B_R^{1/131072}\rfloor\)。两个旧扣减各自用自己的底块，而每个切片的相对矩统一比较到 \(V_S(w_R)\)。七个仿射式在锚点的实际取值均在 \([1,4B_R]\)，斜率绝对值 \(1\) 或 \(5\)。短标记除数自动和 5 及筛截断素数互素，故每个标记使 \(v\) 落入单一模类，保留同一轮行 Euler 因子。对任意固定 \(m\) 及七式同过 \(t\le w_R\) 的任何物理子集，通用八仿射矩给
\[
 \sum_v\prod_i\tau(F_i(v))^m
 \ll_m B_R V_S(w_R)
 \left(\frac{1+\log(B_R+3)}{1+\log(t+1)}\right)^{D_m}.
\]
可重复一个因子填充第八个位置，因为每个正整数的除数个数至少一；重复因子只用于矩的上估。 [共同密度仿射矩](ChenEightAffineMoment39.lean#L301)

## 双尺度归一与同点正项

固定原筛参数和底块秩，再取足够大的横秩 \(Q\)。两个真实 canonical 块分别在 \(N,M\) 同时进入各自的最终范围，享用同一 \(c_0,\alpha_Q,\kappa_Q\)；\(M=5N+1\) 与 \(N\) 的比较只有固定比例。令 \(H=Q\)，\(Y=\lfloor B_L^\gamma\rfloor\)，\(\gamma=\operatorname{maskExponent}(\alpha_Q,H,b')\)，并取 \(\zeta=\gamma/8\)。这给 \(2\le Y\le w_L\le w_R\)，且充分大时 \(\zeta\log(B_R+3)\le\log Y\)。依赖上 \(\alpha_Q=Q^{-3}\)、\(\kappa_Q=\alpha_Q/2^{28}\)，\(\zeta^{-1}=O(Q^4)\)。

左真掩码 \(F_L\) 要求左三式过 \(Y\)。右原掩码 \(F_R\) 要求 \(q,q+2,q+6,q+8\) 过 \(Y\)。对同样的分箱偶阶上掩码 \(U_L,U_R\)，各自误差的 Fourier 代价至多 \(Y^{16(H+b')}\)。右边把整个 \(e_RU_R\) 取固定 AP 后拉回。两个余项在归一尺度 \(N\) 上统一 \(\ll N^{1-\kappa_Q/2}\)，可把右侧固定比例常数吸收为 \(N^{1-\kappa_Q/4}\)。原轮类和目标独立，逐行遮罩保持这一界。 [周期 Brun 上掩码与精确 Fourier 输入](Chen39PeriodicBrunMask.lean#L174)

在各自的真点态公式 \(\nu_i\ge m_i+e_i-d_i\) 中，按左后右展开，同时保留相反端点的真掩码。下界为 \(m_LF_L*m_RF_R\) 加 \(e_LU_L*\nu_RF_R\) 与 \(m_LF_L*e_RU_R\)，再扣原两个 \(d\) 费用和两个 \(U_i-F_i\) 费用。锚点主项 \(\gg(c_0\alpha_Q^2)^2\,N\log^2 B_R\,V_S(w_R)\)，因为 \(\log B_L\ge\frac12\log B_R\)，且全七式锚点通过的同一轮行长 \(\gg N\)。

旧两项的点态 last-occupied 每片保留同侧实际原二式。两个真掩码保证相反端点及附加式在 \(\min(Y,\mathrm{bottom})\) 仍干净，由同一七根相对矩付账。两个辅助 gap 在同理的最低块取得秩支付 \(2^{-2(H+b'j)}\)，在该块以下同侧全部式干净，伙伴的真掩码供给另半边。两类底块总系数分别受 \(\operatorname{poly}(Q)(\delta_Q+2^{-Q})\zeta^{-D}\) 与 \(\operatorname{poly}(Q)2^{-2Q}\zeta^{-D'}\) 控制。旧平方尾在 \(\log^2 B_R\) 权下为 \(O(B_R^{1-c}\log^2 B_R)\)，因为原 \(z_L\ge B_L^{1/16}\)、\(z_R\ge B_R^{1/16}\)。固定大 \(Q\) 后它被共同主项吸收。两个 signed convolution 的 Parseval 在七根主项的统一 \(N/\log^5 N\) 门槛（或更小的 \(N/\log^6 N\)）给幂次例外，再对至多 \(210^2\) 个轮行取并。原目标 \(T=5S-1\) 的拉回是单射。余下每个目标上有 \(\gg_Q NV_S(w_R)\) 个真实同点见证。这一更强的按目标相对下界可用于再扣因子数尾。

## 平方自由与右移因子数

七式正值都 \(\le 4X\)，每个都是 \(v\) 的单射。单项大平方尾按实际取值计 \(\ll X/R\)，其中 \(R=\lfloor X^\eta\rfloor,\ 0<\eta<\gamma\)。两个同向不同式的公共素因子除尽一个非零固定小行列式。对异向的 \(a_i v+b_i\) 与 \(a_j(S-v)+b_j\)，共因子除尽 \(a_i a_j S+a_j b_i+a_i b_j\)，它在原窗严格为正且 \(\ll X\)。故每对大素公共因子总计 \(\ll_\eta X^{1-\eta}\)。删去这些点后的七式乘积平方自由。原六式乘积是 \(5\) 乘该七式乘积的一个因子，且七式都避开 \(5\)，故原六式全积在这条支路也平方自由。

取相对矩 \(m=1\) 并保留其中三项，得到
\[
 \sum_v\tau(5v-2)\tau(q+6)\tau(q+8)\ll B_RV_S(w_R)\zeta^{-D}.
\]
在七式全积平方自由的点，这三项乘积等于 \(2^{\Omega(5v-2)+\Omega(q+6)+\Omega(q+8)}\)。三项总因子数至少为 \(K\) 的成本至多 \(C B_R V_S(w_R)\zeta^{-D}2^{-K}\)。相对正项是 \((c_0\alpha_Q^2)^2 N V_S(w_R)/26880\)，而 \(\zeta^{-1}\ll Q^4\) 与 \(\alpha_Q=Q^{-3}\)。令 \(K=K_0+(4D+12)(\lfloor\log_2 Q\rfloor+1)\)，取固定充分大的 \(K_0\)，可把这笔费用与平方尾各控制在正项的四分之一。这样同一个原窗表示保留两端真陈、全六式平方自由，以及三个未控式的总因子数小于 \(K\)。直接从固定幂粗糙性只会给出 \(O(Q^4)\) 的总因子界。 [实际三项相对尾](Chen39FiveDilatedOmega.lean#L115) [秩上统一正项](Chen39FiveDilatedFinal.lean#L59)

原题还需要同点的 \(5v-2\) 与 \(q+6\) 为素数，以及 \(q+8\) 至多两个素因子。现有矩界的指数尾从固定大 \(K\) 起支付，无法支付上述三个小阈值。

## Lean 核验

- 同两种原权、轮类、例外和七根共同密度的计数见 `double_count_at_ranks`。 [归一窗口](Chen39FiveDilatedFinal.lean#L59)
- 原窗口恢复最多丢两点。`member_data` 给出 \(q+5v=T+2\)、\(p+2=5v\) 的两个素因子计数，以及同一点的 `IsChen q` 和 `IsChen v`。 [原窗口恢复与计数](Chen39FiveDilatedOriginal.lean#L28)
- 逐目标强尾为 \((70+392/\eta)X^{1-\eta}\)。原六式平方自由条件单独加入时至少保留原候选的一半。 [原六式平方自由](Chen39FiveDilatedSquarefree.lean#L155)
- 同时扣除平方自由和因子尾后，`physical_rank_counts` 保留相对下界 \((c_0\alpha_Q^2)^2NV_S(w_R)/53760\)。`original_rank_log_count` 把同一子集送回原窗口，并以同一幂次例外给出 \(c_Q X/(1+\log X)^7\) 的不同右端点。 [七根相对计数](Chen39FiveDilatedOmegaRelative.lean#L109) [原窗口同点全装](Chen39FiveDilatedOmegaFinal.lean#L66)

Lean 4.36.0 的严格编译启用了 `-DautoImplicit=false -DwarningAsError=true`。出口的公理审计为 `propext`、`Classical.choice`、`Quot.sound`。
