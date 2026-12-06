# 39ed 原窗 B 支的大共核

设 \(H_X\) 为 \(X+\lfloor X/2\rfloor<n\le2X\) 中的 \(16\bmod30\) 目标。沿用已编译的 \(C_X,A_X,B_X\)。\(C_X\) 只含真实素数对 \(u,5u-2\)，并截在 \(Y_X=(N_X-21)/5\) 的自然数商，其中 \(N_X\) 是最后一个可能目标。\(A_X\) 再要求 \(C(5u-8)\)，\(B_X\) 再要求 \(C(5u+4)\)，这里 \(C(p)\) 表示 \(p\) 真素且 \(\Omega(p+2)\le2\)。B 支正常见证对应 \(u\in B_X,v\in C_X,n=5(u+v)-4\)，左端 \(5v-2\) 保有完整陈条件。小端目标归入 \(E_X\)，由右端 \(5\) 表示。正对角 \(u=v\) 继续保留，例如 \(X=23,n=46,u=v=5\) 的两个强制伴随均为 \(25\)。[原窗定义和小端](Chen39CommonCoreCount.lean) · [实际对角](Chen39CoreSumsetCapacity.lean#L407)

## 有限容量

令 \(L_X=\{u:X+\lfloor X/2\rfloor+5\le10u\}\)。由目标下端，B 的每个实际无序对至少一端在 \(L_X\)。记 \(b=|B_X|,c=|C_X|,b_L=|B_X\cap L_X|,c_L=|C_X\cap L_X|\)。B 目标数至多 \(b_Lc+bc_L\)。精确的无序候选容量等于全无序容量减去两端均小的容量。写 \(b_S=b-b_L,c_S=c-c_L\)，这个差为
\[
 b(c-b)+\binom{b+1}{2}
  -b_S(c_S-b_S)-\binom{b_S+1}{2}.
\]
候选经 \(n=5(u+v)-4\) 取像并与 \(H_X\) 相交，得到精确 B 目标集。不同无序对允许落在同一目标。[有限容量与原窗取像](Chen39CommonCoreShell.lean)

令 \(I_X=A_X\cap B_X\)，\(J_X\) 为存在同一个 \(u\) 见证两支的目标。\(J_X\) 精确是 \((I_X,B_X)\) 无序对的同一原窗取像，故
\[
 |J_X|\le |I_X\cap L_X|\,b+|I_X|\,b_L.
\]
两个右端仍为 \(5u-8,5u-2\)。若同点重叠，A 左端比 B 左端大 6，恰检验另一核心 \(v\) 的 B 条件。两支由不同 \(u\) 覆盖同一目标还会额外重叠。Lean 给出 \(|G_X|+|J_X|\le |E_X|+|A_{\mathrm{targets}}|+|B_{\mathrm{targets}}|\)。[同点交叠与总容量](Chen39CommonCoreShell.lean)

## 跨尺度增长与余项

以 \(\ell=\log X\)、\(V=1+\log\ell\) 记号，已证两线式上筛对 \(r=5\) 给每个 \((Y,2Y]\) 的真共核上界 \(O(Y/\log^2 Y)\)。Lean 用 \(Y=\lceil N/2\rceil\) 强归纳得到累计界，故 \(c\le KX/\ell^2\)。既有实际右端四维上界给 \(b\le KXV/\ell^4\)。若 B 在某个充分大的尺度上覆盖至少 \(\rho X\) 个目标，同一常数 \(k>0\) 满足
\[
 c_L\ge k\ell^2,
 \qquad b_L\ge k\ell^2\quad\text{或}\quad Vc_L\ge k\ell^4.
\]
总容量 \(|B_{\mathrm{targets}}|\le bc\) 还给 \(b\gg_\rho\ell^2\)。冻题若成立，则每个充分大的 \(X\) 上，要么 A 覆盖至少 \(X/960\) 个目标，要么上述大核结论以固定常数成立。[两线式上筛](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/TwinPrimes/CofactorTwoLinearSieve.lean#L2969) · [尺度化定理](Chen39CommonCoreShell.lean)

当 \(Y\ge3X\)，实际的大核壳 \(C_X\cap L_X\) 与 \(C_Y\cap L_Y\) 不交。这些尺度的壳可对互不相交的库存求和。若 B 在所有足够大的 \(3^j\) 都覆盖固定正比例目标，则取 \(j\in[\lfloor m/2\rfloor,m]\)，在 \(3^m\) 以前累计得到 \(\gg m^3\) 个真共核。这个最后的求和推论是纸面推导，有限不交与求和界已编 Lean。[有限不交求和](Chen39CommonCoreShell.lean)

原窗坏集精确等于 \(H_X\setminus(E_X\cup A_{\mathrm{targets}}\cup B_{\mathrm{targets}})\)。因此只需在 A 和小端剩下的目标上，给 B 支无见证点数一个幂次节省，便能完成该目标余类。这里需要真 \(B_X\)-\(C_X\) 配对在指定同一点 \(5(u+v)-4\) 出现。壳库存界给出覆盖的必要门槛，固定仿射真素对的联合分布仍是这条归约的未证输入。[坏集等式](Chen39CommonCoreShell.lean)
