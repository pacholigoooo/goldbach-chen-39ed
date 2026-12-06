# 39ed 固定五支路的 Lean 接口核验

设 `t = q + 6 = 5u − 2`，`q + 8 = 5u`。这里 `P₂` 指按重数计的素因子数至多二。固定五的纸面切换对原窗每个 `n ≡ 1,4 (mod 5)` 的目标给出真素 `u`、平方自由的 `P₂` 数 `t`，以及 `q,q+2,n−q,n−q+2` 的固定幂次粗糙。这个密度下界可接入已核验的 Lean 传递，在 `O(X^(1−ρ))` 个目标之外把同一候选的左端升级为真 Chen。冻结题仍要求 `q` 和 `t` 为真素，并要求 `q+2` 为 `P₂`。[原窗声明](../../public/statement.txt) [逐目标的纸面切换](39ed-固定五的陈氏P2切换.md) [Lean 传递](Chen39AffineP2Transfer.lean)

## 官仓声明

本地官仓对象为 `a94659dfad0b36fbbf2c2e84df24bc018e47e5d3`，树 `5322c40810ad6094ff05d7b2b3e709afab613d51`，提交时间 `2026-12-02T02:19:35+08:00`。下列位置按该对象的源码行号读取。

| 声明 | 量词、参数和可用范围 |
| --- | --- |
| `Conjectures.TwinPrimes.CofactorTwoLinearSieve` | 对每个 `Y ≥ 3` 和每个奇素数 `r`，`Y < s ≤ 2Y` 中 `s,rs−2` 同为真素的点至多 `CY/log²Y`。可代 `r=5`，方向是上界。`CofactorSieveRootCount` 是局部根数，`CofactorSwitch` 是互补除数换元，两者没有提供素数质量。 [两斜率上界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a94659dfad0b36fbbf2c2e84df24bc018e47e5d3/lean/Conjectures/TwinPrimes/CofactorTwoLinearSieve.lean#L2969) |
| `Conjectures.TwinPrimes.FifthRootRoughPrimeMass` | 对每个充分大的 `X`，`X<p<51X/50` 的真素 `p`、`minFac(p+2) ≥ Nat.nthRoot 5 X` 有加权下界 `cX`。斜率为一，并且在该截断可以出现三个或四个大素因子。`RoughWindowPrimeExtraction` 另外要求平方污染和互异半素数污染的上界，应用时必须独立支付后一项。 [五次根下界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a94659dfad0b36fbbf2c2e84df24bc018e47e5d3/lean/Conjectures/TwinPrimes/FifthRootRoughPrimeMass.lean) [污染条件](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a94659dfad0b36fbbf2c2e84df24bc018e47e5d3/lean/Conjectures/TwinPrimes/RoughWindowPrimeExtraction.lean#L119) |
| `Conjectures.Goldbach.ChenPairAdmissibleShifts` | 每个固定 `H` 对全部偶非零 `h,k`、`max(|h|,|k|) ≤ (log X)^H` 一致。局部容许的偶数目标在 `O(X^(1−δ))` 个例外之外有 `p+q=n`、两端真素、`p+h,q+k` 为真 `P₂`。固定两斜率条件会要求 `h=4u−2 ≍ X` 且随同一见证变动。把 `u,t` 作为两端还必须强制 `t=5u−2`，即在和 `6u−2` 的行内指定具体分解。 [精确移位类型](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a94659dfad0b36fbbf2c2e84df24bc018e47e5d3/lean/Conjectures/Goldbach/ChenPairAdmissibleShifts.lean#L5831) |
| `Conjectures.Goldbach.ChenPrescribedProgressions` | 两个普通 Chen 端点，`d ≤ (log X)^k` 且 `gcd(d,6)=1`，指明两端约化配对。在相应行上有 `O((X/d)^(1−δ))` 个例外。它控制静态同余类，`t=5u−2` 和四个伴随式的固定幂次掩码仍需供给。 [指定级数类型](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a94659dfad0b36fbbf2c2e84df24bc018e47e5d3/lean/Conjectures/Goldbach/ChenPrescribedProgressions.lean#L1960) |
| `ChenForcedThree`、`ChenCoprimeShiftProducts`、`ChenOppositeShifts` | 前者把可整除 `p+2` 的一次 `3` 除掉，再要求商 `P₂`，所以整量可能是 `P₃`。在 `n ≡ 4 (mod 6)` 两个大素端点都余 `5`，无需除 `3`，给普通 Chen 对。后两条分别对 `n ≡ 4 (mod 6)` 给两个 `+2` 型普通 Chen 与伴随式互素，对 `n ≡ 0 (mod 6)` 给一正一负的 `P₂` 移位。分别是幂次例外集结论。 [强制三](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a94659dfad0b36fbbf2c2e84df24bc018e47e5d3/lean/Conjectures/Goldbach/ChenForcedThree.lean#L43736) [互素伴式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a94659dfad0b36fbbf2c2e84df24bc018e47e5d3/lean/Conjectures/Goldbach/ChenCoprimeShiftProducts.lean#L37617) [反向移位](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a94659dfad0b36fbbf2c2e84df24bc018e47e5d3/lean/Conjectures/Goldbach/ChenOppositeShifts.lean#L35645) |
| `Conjectures.Goldbach.FareyMatchedSemiprimeCofactors` | 对有幂次例外集的偶数 `n`，两个加数各恰有两个素因子，最小因子超过 `⌊n^(1/3)⌋` 并互相比在二倍内。加数是自由分拆的两个半素数。 [匹配半素数类型](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a94659dfad0b36fbbf2c2e84df24bc018e47e5d3/lean/Conjectures/Goldbach/FareyMatchedSemiprimeCofactors.lean#L7676) |
| `OAI.LargePrimeGaps.roughFifthBVSubHalf` 和 `all_classes_progression_typeII` | 前者给每个固定 `σ<1/2` 的真素数单序列 BV。后者给固定 `r`、一个约化类 `b` 下未中心化的双线性指数和上界。取零频率时有理近似可取分母 `1`，右侧保留行列长度因子，并且没有减去约化类主项或对模数作绝对误差平均。 [素数 BV](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a94659dfad0b36fbbf2c2e84df24bc018e47e5d3/lean/Conjectures/Goldbach/RoughFifthMass.lean#L43576) [固定模 Type II](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a94659dfad0b36fbbf2c2e84df24bc018e47e5d3/lean/Conjectures/Goldbach/SevenFactorProductShift.lean#L4785) |

## 切换中的三素积和数值余量

Matomäki–Shao 引理 8.2 印出的任意有界双序列量词可由模 3 检验。取零频率，主模取 1，两个坐标同取余 1 的指标，则模 3 余 1 有正比例的全部积，减去约化类均值还剩约一半。切换的有效输入是 BFI 定理 0(b) 的一侧 Siegel–Walfisz 条件。两类三素积都能将该侧取为一枚高素数，另一侧是有序重数至多二的两素卷积。BFI 在所有约化类上取最大值，故能把 `150 d_A d_T` 做分布模数，覆盖每个目标产生的 CRT 类。[Matomäki–Shao，引理 8.2 和附录 B](https://arxiv.org/pdf/1512.03213#page=35) [BFI，定理 0(b)](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6385-11511_2006_Article_BF02399204.pdf#page=10)

取相对宽 `Δ = (log X)^(-L)` 的乘法网格。素数侧从高素阈值开始用完整网格格子，以保持 Siegel–Walfisz 端点差与二范数的归一。乘积窗中完整的箱使用 BFI，穿边箱仅落在总长 `O(XΔ)` 的两个短 `t` 段。每个整数的有序三素重数至多六，所以穿边箱在每个模数 `d` 上的约化类误差至多 `O(XΔ/φ(d)+1)`。加所有带根数权的模数仍有任意对数节省，因为 `d ≪ X^(1/2−ε)`。BFI 的约化总量也可换成全量，每个 `d` 只有 `O(1)` 枚能整除三素积的 `≥ X^(1/10)` 素因子，一枚因子只带来 `O(X^(9/10))` 的整数位置。除以 `φ(d)` 再对模加总仍为可忽略的幂次误差。

积分交叉核验以 `2e^γ` 归一。记 \(G(s)=\int_3^s\log(v-2)/(v-1)\,dv\)。下筛系数与一次标记积分分别为

\[
 L=\frac{\log4+\int_3^4G(s)/s\,ds}{5},\qquad
 B=\frac{\log8}{5}+\int_3^4\frac{G(s)}{s(5-s)}\,ds.
\]

恰有一个低因子的无序三素积分为 \(J=\int_{1/10}^{1/3}\log(2-3h)/(h(1-h))\,dh\)，而全高三素积分随高阈值指数趋于 `1/3` 时趋零。`J` 的扣项系数为 `1/10`，即陈氏权的 `1/2`、换向 Mertens 比的 `3/5` 与 `F(3)/(2e^γ)=1/3` 的乘积。`u` 的窗长放大五倍而 `φ(150)=5φ(30)`，两个方向的首模质量相等。

由 \(G(s)\le(s-3)\log2/3\) 得 \(L-B/2\ge(19/240)\log 2\)。对于 \(0\le x\le7/10\)，\(\log(1+x)\le x-5x^2/17\)，代入 \(x=1-3h\) 并积分得

\[
 J\le(12/17)\log(10/3)+(54/17)\log(20/27)+21/34<0.515.
\]

用 `log 2 > 0.693` 得 \(L-B/2-J/10>0.0033\)。这些对数界可由 \(\log z=2\sum_{j\ge0}x^{2j+1}/(2j+1)\)，\(x=(z-1)/(z+1)\)，及正项级数的几何尾界核对。这里用 `log(20/27) = −log(27/20)` 选择所需的尾界方向。[附录 A 的陈氏权](https://arxiv.org/pdf/1512.03213#page=30)

## 左陈支撑和剩余素性

`p2Right` 把旧右表中的 `q+6` 素因子上限收紧到二。原通用 `chen_fibers_of_relative_supply` 的左筛只用右表的物理区间、四式粗糙、归一供给和有限权的范数界。真正的输入是 `RelativeRoughSupply β hardTargets p2Right`，即某个固定正 `a` 使每个足够大尺度、每个硬目标的同点粗糙数至少为 `a X · density (rightRoots n) ⌊X^β⌋`。这里允许 `0 < β ≤ 1` 并在纸面选择 `β < 1/10`。`card_le_roughFiber_of_prime_cofactor_p2` 把 `u` 计数用 `q=5u−8` 单射移入这个有限纤维，重用原物理窗口。只需右四式的乘积平方自由，纸面的六式全积平方自由蕴含它。[原通用转移](../../tools/Chen39CofactorChenTransfer.lean#L32) [有限单射与 P₂ 专门化](Chen39AffineP2Transfer.lean)

纸面密度在 `q+8` 坐标统计 `{0,2,6,8,n+8,n+10}`，是 Lean `q` 坐标集合逐个加 8 的像。Lean 在 `ℓ≤7` 用空根集，纸面从 `ℓ=7` 开始，`ℓ=7` 的一个因子至少 `1/7`。因而纸面下界给出所需的 Lean 归一供给，只改固定常数。接上专门化后，每个例外集外的硬目标有至少 `c X · density (rightRoots n) w` 个候选，右端 `P₂` 与真素余因子原样保留，左端为真 Chen，且 `⌊X^α⌋≤w≤⌊X^β⌋`。旧平方自由损失定理可对转移后的六式全积再作删减。[根集](../ChenSixRoughWindow.lean#L153) [Lean 小素数口径](../../tools/QuantRowsToJoint39FourMoment.lean#L235) [单侧平方自由界](../Chen39OneSidedSquarefree.lean#L63)

同点 `P₂` 到真素的差异可直接核算。取 `X=5400,n=8104,q=4547,p=3557,u=911`。这些数在原物理盒且 `n` 属硬行，`u≡11 (mod 30)`，`q,q+2,p,p+2,u` 均为不同的素数，`q+8=5·911`，`t=29·157`，全积平方自由且除固定因子 `5` 外都避开 `≤28` 的素数。该点满足中间结论的素因子与窗口约束，`t` 确实为合数。它展示了单个见证的差距，其他分拆仍由冻结问题判定。

## 复编

```powershell
Set-Location 'goldbach-two-sol-1130/lean'
$source = 'goldbach-chen-39ed/normal-sol'
$audit = 'tools/audit39public'
$main = Join-Path (Get-Location) '.lake/build/lib/lean'
$base = & "$bin/lake.exe" env (Get-Command pwsh).Source -NoProfile -Command '$env:LEAN_PATH'
$env:LEAN_PATH = "$main;$source/.sparse-dynamic-build;$source/.d32e2e-audit-build;$audit/finitefamily;$audit;goldbach-chen-39ed/fast-sol/.build;$base"
$env:LEAN_NUM_THREADS = '1'
& "$bin/lean.exe" '-DautoImplicit=false' '-DwarningAsError=true' "--root=$source" "$source/Chen39AffineP2Transfer.lean"
```
