# 39ed 中段双线性与同点零频审计

完整的原窗结论仍缺真实联合右库存的正下界。以下显式系数都先在同一低粗左端的原真素母列单位
\[
 M_n=|I_q|V_0(n,Z)V(.104,.001,.001)/\phi(1050)
\]
中计算。困难行是 \(X+\lfloor X/2\rfloor<n\le2X,\ n=4,16\bmod30\)，\(q\in I_q=(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]\)，\(q=47\bmod150\)，模 7 取同点合法类，轮模 1050。写 \(p=n-q,\ t=q+6,\ v=q+2,\ u=(q+8)/5\)。固定 5 恰出现一次，所有 \(\Omega\) 计重。

## 无条件中段上费和正库存

在 \(t=rs\) 的真实双素列，\(r<s,\ .105<\log_X r<.491\)，直接保留 \(q=rs-6\) 真素、\(u=(rs+2)/5\) 真素、\(v=rs-4\in P_2\)。将 \(v\) 分为真素、确有小标 \(k\mid rs-4\)、以及粗大因子三类，各用其自己的物理双素积 BV 和三色 Selberg 分母。在同单位中全部费不超过 \(.00204\int_I d\alpha/[\alpha(1-\alpha)]\)。独立内部带 \([.29,.31]\) 的实际原权费 \(<.000195 M_n\)，原小端半标正点权费 \(<.000098 M_n\)。整个中心带的实际原权费 \(<.004298 M_n\)。真左陈再加同一 \(Z\) 低粗条件是上界中的真实子掩码。此上费不能直接从未保留真 \(u,v\in P_2\) 的下计数中扣除。 [耦合半素上费与有理证书](CoupledSemiprimeFees.md)

回到原 \(t\)-指定母列，还得无条件正质量 \(>.00090 M_n\)。同一 \(q\) 真实为素，\(t\) 真素或平方自由半素 \(rs\) 且 \(X^{.105}<r<X^{.499}\)，两个伴随 \(v,u\) **各自真实合数**，有一枚真因子属于 \((X^{.001},X^{.2499}]\)，并各自 \(\Omega\le19\)。双伴随实合条件下的有理余量为 .0009509317736969491。严格的已知 .491 高端适用于原来没有这两枚必有因子条件的库存。在改指定 \(v\in P_2\) 的母列，还得到 \(t,u\) 同有真实因子的质量 \(>.0106M_n\)，两指定因子均在 \((X^{.0012},X^{.18}]\) 时 \(>.0027M_n\)。转到真左陈 \(p\) 只继承正隐常数和较低的 ranked 左粗截点 \(w\)，不沿用这些显式系数。 [真实同点双合库存](DominantColourDoubleComposite.md)

## 真实联合矩所需的单侧输入

令 \(x(m)=(\mu*\log^2)(m)/\log^2 m\)。平方自由支撑上，素数取 1，半素 \(rs\) 取 \(2\log r\log s/\log^2(rs)\in(0,1/2)\)，三枚或以上素因子取 0。在指定 \(v\in P_2\) 的真素 \(q\) 母列，写 \(x=x(t),y=x(u)\)。对称多项式
\[
 H_d=xy(3xy-x-y)R_d(x,y)^2,\qquad R_d(1,1)=1
\]
在真双素点恰为 1，在任何错误点均非正。真实双线性母列和第二半素的真小标给出其负耗的严格二维有理 Gram 界；令同载体真双素对数总量为 \(N(n)\)，则
\[
  0\le N(n)-\sum(\log q)H_d\le f_dM_n .
\]
总次数 12、14、16、20 的 \(f_d\) 可分别取 \(3.591\cdot10^{-8},2.2900\cdot10^{-9},1.200\cdot10^{-10},2.337\cdot10^{-13}\)。只需一种这样的同点普通有号混合矩有下界 \(cM_n>0\) 即能调用原冻结右库存转移。它的数值精度无需为 \(X^{-\epsilon}\)，但不能以各个形式的独立无号统计代替。二级切换保留了另一真半素的真实标记形状。带标项用有理积分，大因子项的 Christoffel 核上确界由 Legendre 方程的单调 Sonin 量严格取得。 [详细定理、矩系数和优化器](CoupledSemiprimeFees.md) · [点态 Lean 核查](CoupledSignedGate.lean)

旧的独立边际阈值已被严格排除。真 \(v\in P_2\) 指示下，两个单式签名素下权 \(P(t),P(u)\) 均至多各自的素数指示，而真素边际和 \(<.02460M_n\)，真实母列总重 \(>.03522M_n\)。所以 \(\sum\log q(P(t)+P(u)-1)\le-.01062M_n\)。用两条独立正计数或用粗双合补仓留下的 \(2\cdot10^{-6}M_n\) 不能跨过该差。 [算术排除](DominantColourDoubleComposite.md)

## 真左陈傅里叶与小模边界

若能得到目标的真实右库存 \(K\ge X^{1-\gamma}\)，并且右四根模型在所有 \(d\le X^\lambda\) 上有带一个固定除数幂的普通 BV 误差 \(O(K/\log^3X)\)，则可用真左陈 canonical model/debit 并在**稀疏库存自身尺度**重付 debit。任给固定 \(0<\lambda<.104\)，可选足够小固定 \(\gamma>0\)，得到除幂次例外外 \(\gg K/\log^2X\) 个同点证人。模 7 的右库存仅需两组——类 3 和类 \(\{2,4\}\)，后一组无需在 2、4 间单独等分。真正左残差的 Bessel 估计为 \(X^{2-2\sigma}K\)，强迫的左低粗为 \(w=\lfloor(3\lfloor3X/5\rfloor)^{2/Q^3}\rfloor\)。 [稀疏真左转移](SparseActualChenTransfer.md) · [真实左频谱参照](ActualChenReferenceEnergy.md)

亚幂小模精度不能代替正幂级。由任意已有的真实库存 \(K_0\gg X/\log^A X\)，可选素数 \(m\asymp e^{\sqrt{\log X}}\)，抽取单个真实余类 \(q=a\bmod m\)。新库存有 \(K_S=X^{1-o(1)}\)，在所有 \(d\le m^{1-\epsilon}\) 上的全部 AP 统计与原库存按实际 \(K_S/K_0\) 缩放后的统计相比，带任一固定除数幂的总误差只需 \(K_S m^{-\epsilon/2+o(1)}\)。然而 \(n=a\bmod m\) 使全部物理 \(p\) 合数，漏 \(X^{1-o(1)}\) 个目标。证明在每个被测试 AP 内重定标做加法大筛，无需假设原库存自身等分。另由真实素数的差六路径着色，可以同时按半份保留极多单式乃至互补多式真实统计至平方根误差，但被抽稀的集合内部完全没有差六对。 [真实库存亚幂掩盖](ActualSubpowerAPDisguise.md) · [真素抽稀的同点反例](TruePrimeThinningNoGapSix.md)

若只有真右库存 \(K\gg\log^2 X\) 及到固定多对数级的普通 AP 偏差 \(O(K)\)，用真 Chen 左端的四根二阶上筛和实际配对能量，仍能推出 \(\gg X\) 个不同原窗硬行目标；这是正密度结论。任意库存 \(K>0\) 完全不给 AP 数据时，也得到 \(\gg X/[(\log X)^2/K+(\log\log X)^2]\) 个不同且实际同点的目标。 [较少库存的实际覆盖](PolylogInventoryManyTargets.md)

## 复算

从工作区根目录运行以下 PowerShell。Python 给有理主项界与实际整数有限审计；Lean 只核点态逻辑。所有渐近输入的适用层次在以上正文写明。

~~~powershell
$bilinearPart = 'goldbach-chen-39ed/astra-central/bilinear-part'
& $bilinearPython "$bilinearPart/verify_double_composite.py"
& $bilinearPython "$bilinearPart/verify_coupled_fees.py"
& $bilinearPython "$bilinearPart/verify_joint_gram.py"
& $bilinearPython "$bilinearPart/verify_signed_joint_gram.py"
& $bilinearPython "$bilinearPart/verify_live_joint_detector.py"
$bilinearRoot = (Get-Location).Path
Set-Location 'goldbach-two-sol-1130/lean'
lake env lean "$bilinearRoot/$bilinearPart/CoupledSignedGate.lean"
~~~

有限审计取 \(X=30,000,000,\ q=347\bmod1050\)，在原窗内首 120 个 \(n=64\bmod1050\) 中得到 353 对全积平方自由、三个端点均真陈的见证，涵盖 115 个不同 \(n\)。其中 \(45,000,964=19,880,417+25,120,547\)，\(p+2=13\cdot1,529,263\)，\(q+2=25,120,549\) 为素，\(q+6=25,120,553\) 为素，\(q+8=5\cdot5,024,111\)。剩余 5 行只是在这个特定轮类和子窗中未找到。有限结果未被用作渐近联合矩下界。

同一批实际整数上，按 \(\log q\) 加权的真见证总量为 6022.556723903378。总次数 12 的正 Gram 权给伪点的总费用为 0.035224187990376306，同次数的有号 Gram 权在伪点的负损失为 0.22519462828684791。前述两数采用浮点值复算，有理渐近费用由另两支 Gram 脚本独立验证。

若困难轮类的指定子窗已供给 \(K\gg X/\log^4X\) 个真右点，且 \(v\) 幂次粗，则同一原窗已有 \(\gg X\) 个目标可配真左陈。此正比例结论只需右点数的下界。四根 Selberg 上筛自动给出多对数模单类上界；左陈平移重叠的奇异因子由正因子展开和截断控制。证明见同目录 PolylogInventoryManyTargets.md。正比例结论并未给出题设幂省例外集。
