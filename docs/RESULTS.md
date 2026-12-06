# 39ed 成果总览

本文统一符号并标出各结论的适用范围。历史稿可能使用不同的 $L,H$ 和左右端记号。下文用 $P_j$ 表示按重数至多含 $j$ 个素因子的数，$C(t)$ 表示 $t$ 为素数且 $t+2\in P_2$。右端合格指 $C(q)$ 且 $C(q+6)$。

设 $T_X$ 是[题面](../public/statement.txt)选出的整数，$R(n)$ 是使 $C(n-q)C(q)C(q+6)=1$ 的不同 $q$ 的个数。原题需要对所有充分大的整数 $X$ 证明

$$ \#\{n\in T_X:R(n)=0\}\le C X^{1-\delta},\qquad 0<\delta<1. $$

这里有三个不同的计数对象。一个 $n$ 有多组表示时，在命中数中只计一次。窗位是选取子区间时的整数位置。窗位的例外界也不能替换成目标的例外界。

## 一、完整表示能覆盖哪些目标

### 固定、移动和成组的右端

1. **固定五与四连。** [公开 Lean 稿](../public/7246/ChenHitsLogarithmic.lean) 从上游陈筛块出发，在每个充分大尺度得到 $\gg X/L^4$ 个不同的 $p+5$，其中 $L=1+\log(3X+1)$。去掉右边界的 18 个位置，每个剩下的 $p$ 给出 $p+5,p+11,p+17,p+23$ 四个目标。五枚右端 $5,11,17,23,29$ 都为陈素数，尤其 $23+2=5^2$ 要计两次。将起点按模 24 分为四类并取最大一类，得到同阶的互不重叠四连。[公开推导](../public/8185.md) · [有限集合的平移与计数](../extensions/ChenWindowTransfer.lean)
2. **对数平方和最小右端。** [后续独立文件](../goldbach-chen-39ed/ChenRightWindowLogTwo.lean) 的 `right_window_all_mod_thirty_hits_log_two` 对每个 $s<30$、$s\equiv4\pmod6$，先选定一个 $q\in\{5,11,17,23\}$，再对每个充分大的 $X$ 保证这一类至少 $cX/L^2$ 个真目标。`least_right_almost_linear` 则给出另一种量词。任给 $\varepsilon>0$，存在 $c>0$，使每个充分大尺度、每枚 $q\le c\log X\log\log X$ 且模六余五的合格右端，都是至少 $X^{1-\varepsilon}$ 个目标的最小合格右端。
3. **移动窗口和多枚右端。** 对 $q\le X$、$q\equiv5\pmod6$ 的合格右端，取 $d\le X^\theta$ 及可选代表 $a\equiv5\pmod6$、$\gcd(a(a+2),d)=1$ 的左端类。原窗内 $n\equiv a+q\pmod d$ 的真命中至少为 $cX/(dL^2)$。右端族 $F$ 可随 $X$ 改变。令 $m=|F|$，$J=1+\log(2+\log X)$，合并时利用交集上界得到至少 $cmX/(L^2+KmJ^2)$ 个不同真目标。[移动右端](../goldbach-chen-39ed/Chen39MovingRightRows.lean) · [去重](../goldbach-chen-39ed/Chen39RightInventoryGrowth.lean) · [逐条复核](../goldbach-chen-39ed/review-astra/原窗均匀真命中独立复核.md)
4. **条件不能随意删。** $7,13$ 虽为陈素数，取 $q=7$ 却迫使 $p\equiv3\pmod6$，只能是 3。取 $q=11$、目标模 30 余 16，则 $p\equiv5\pmod{30}$，只能是 5。两种情况都不支持大尺度的统一下界。
5. **有限模数覆盖。** 37 枚不超过 1,187 的真右端可同时处理至多四个不同的素模，99 枚不超过 8,087 的可处理五个。对指定模数 $\ell\ge5$，必须同时避开 $q\equiv n,n+2\pmod\ell$。五素模有[局部 Lean 证书](../tools/Chen39FivePrimeCover.lean)和[推导](../tools/Chen39HigherPrimeCover.md)。十一素模使用 3,259 枚不超过 1,749,611 的真右端，有[整数复核程序](../tools/CheckChen39ShortProgressionCover.cjs)和[说明](../goldbach-chen-39ed/Chen39ShortWindowTransfer.md)。局部相容仍要配合左端分布定理。

### 每一窗、好窗位与成组目标

| 版本 | 结论及验证范围 |
| --- | --- |
| $H\ge 5X^{0.96732}$ | [逐窗稿](../goldbach-chen-39ed/队员进展/小右端平移-Astra.md) 对原窗中的每个这样的子窗和 175 条合格模 1050 类分别给出 $\gg H/\log^2 X$ 个不同真目标。左伴随还平方自由且通过 $X^{0.0625}$ 粗筛。向外取整的[数值余量](../evidence/small-right/wuRectangle96732.json) 大于 0.00165604。解析分布和误差估计仍需完整复核。 |
| $H\ge X^{0.95525}$ | [四块均方稿](../goldbach-chen-39ed/队员进展/队长-短窗四块均方.md) 对含有好整数位置的子窗给出逐行下界。例外为 $O(X^{1-\eta})$ 个**窗位**，$\eta>0$。详见[相关复核](../goldbach-chen-39ed/review-astra/真三陈与窗位-20261205.md)。 |
| $\theta=0.95232$ | [数值候选](../evidence/small-right/wuRectangleAlmost95232.json) 的余量大于 0.00119693。多素积引理及模 1050 上的一致性未核完。候选结论只给对数节省的坏窗位界。 |
| 短距离成组 | [四连供给](../goldbach-chen-39ed/Chen39SmallRightCommonPowerWindow.md) 与[组合推导](../goldbach-chen-39ed/队员进展/队长-对数短距离内的完整真目标.md) 在其长窗前提 $H\gg X^{0.97018}$ 下给出同一行的 $4\cdot 2^k$ 点组，直径 $O_k((\log X)^{2^k})$。$k=2$ 给 16 点。该推广尚未完成独立复核。 |

逐窗使用的六枚右端为 $5,11,17,23,41,107$。对 $b=4,10,\ldots,1048$，选最小的合格 $q$ 使 $\gcd((b-q)(b-q+2),1050)=1$。六枚分别服务 75、60、20、10、5、5 行。[轻量复核](../scripts/verify.py) 可直接枚举这一步。固定的六枚无法覆盖正比例的目标。对任何固定的 $m$ 枚，$\#\text{命中}\le m\pi(2X)=o(X)$。

另有[小右端稿](../evidence/small-right/39ed-details-final.md)讨论在增长范围内只有一枚合格端点的构造、指定步形和多重表示。189 枚右端的构造对每一行给出很多有两个不同**素数**左端的目标。两条左伴随的因子数有固定上界，仍未降至二。[两素左端细证](../goldbach-chen-39ed/队员进展/固定右池双真素左端-细证.md)

## 二、幂次例外外保住哪些条件

**共同见证是关键。** 下表每一行各用一组权或一条证明链。即使两行分别在同一目标 $n$ 上成立，它们选出的 $q$ 仍可能不同。

| 结果 | 同一表示中成立的性质 | 剩余条件 |
| --- | --- | --- |
| [固定阶局部 Lean 定理](../goldbach-chen-39ed/Chen39PowerPositive.lean) | 某些固定 $c,\gamma,\delta>0$，除至多 $1050^2 X^{1-\delta}$ 个目标外，每个目标有至少 $cX/(1+\log X)^6$ 个不同 $q$。同点 $C(p),C(q)$，$q\equiv5\pmod6$，$25\nmid q+8$。设 $K=\lfloor1/\gamma\rfloor$，则 $q+6$ 与去掉可能的一枚 5 后的 $q+8$ 各为 $P_K$ | 原 $q+8$ 至多为 $P_{K+1}$。还缺 $q+6$ 的素性与 $q+8\in P_2$。[普通证明链](../tools/QuantRowsToJoint39.md) · [历史公理输出](../evidence/lean/build.txt) |
| [单移位换尾稿](../goldbach-chen-39ed/队员进展/差六单移位的两处换尾.md) | $C(p)$、$q$ 素，$q+6$ 为素或两个不同大素数之积。已复核的旧分支截止为 $X^{0.2927368}$，文中另列 $0.2994$ 纸面移植 | 两条右伴随仍须合格。使用文中的左端转移和中央窗限制 |
| [双伴随稿](../goldbach-chen-39ed/队员进展/真实和集-Sol-双真伴随的九阶中心.md) | $C(p)$，$q+2,q+8\in P_2$。可先指定一个中心为 $P_9$，另一个为 $P_{24}$ | 两个中心需同时为素。保留原稿的分布和转移前提 |
| [Wu 同权稿](../goldbach-chen-39ed/队员进展/Wu同权的二十四阶外伴随-Sol.md) | $C(p),C(q)$，$q+6\in P_9$，$(q+8)/g\in P_{24}$，普通行 $g=1$，强制五的行 $g=5$ | $g=5$ 时原数的上界加一。依赖稿中的统一实零隙和左端转移 |
| [强实零分支](../goldbach-chen-39ed/队员进展/队长-例外零四根周期.md) | 在额外的实零条件下研究两枚中心同为素的可能性 | 所需门槛未经无条件证明，见[条件复核](../goldbach-chen-39ed/队员进展/强实零定向真双素独审.md) |

更早的[对数截点版本](../goldbach-chen-39ed/ChenNearRightStandalone.lean)把固定的真陈对与额外两式的粗筛分开计数。[稀疏右库转移](../goldbach-chen-39ed/Chen39LogSparseTrueLeft.md)允许先选右库，再把通过小轮的供给转成真陈左端。仍需为真实右库证明足够多的存活点。

## 三、完整结论会迫使什么成立

只看 $n\equiv16\pmod{30}$。小加数 $p\le5$ 或 $q\le5$ 只能覆盖 $o(X)$ 个目标。其余表示里，模 6 和模 5 联合限制使 $q\equiv17$ 或 $23\pmod{30}$。第一种取 $u=(q+8)/5$，第二种取 $u=(q+2)/5$。由 $\Omega(5u)\le2$ 得 $u$ 为素数，且 $5u-2$ 也是素数。一个 $u$ 最多产生两枚 $q$，每枚最多覆盖 $\pi(2X)$ 个目标。因此若整题成立，每个充分大的 $X$ 都有 $\gg\log X$ 枚这样的 $u\le X$。[公开计数](../public/8185.md)

[更强的条件必要定理](../tools/Chen39HardDichotomyUpgrade.lean)推出至少一种固定三素图样无穷发生。两支均要求 $u\equiv5\pmod6$。

- $u,5u-8,5u-2$ 同为素数，且 $5u-6\in P_2$。
- $u,5u-2,5u+4$ 同为素数，且 $5u+6\in P_2$。

两支都含相差六的素数。这说明了从局部命中跃迁到整窗覆盖时必须跨过的障碍。另见 [A、B 两支的共同左端](../goldbach-chen-39ed/fast-sol/ap83b0918-triple/README.md)和 [B 支重叠](../goldbach-chen-39ed/fast-sol/b-prime-overlap/README.md)。

## 四、三条可继续推进的归约

**同余和逆矩。** [第二份公开 Lean 稿](../public/7246/ChenRightWindowReduction.lean)给出 $n=p+q$、$n+6=r+s$ 且 $p\equiv r\pmod d$ 的四陈匹配。对固定 $k$，可同时处理 $7\le d\le(\log X)^k$、$\gcd(d,30)=1$，见证允许随 $d$ 改变。取 $k=1$ 的匹配集合 $S_X$。如果 $\sum_{n\in S_X}(1+R(n))^{-1}\ll X^{1-\eta}$ 对某个 $\eta>0$ 成立，每个失败目标恰贡献一，合并匹配外的例外即得原题。逆矩估计保留为参数。

**大频率下界。** 在模 $M=4X+1$ 上，取 $a(p)=1_{C(p)}$、$b(q)=1_{C(q)}1_{C(q+6)}$，两者都截在 $[2,2X]$。按非归一化 Fourier 变换保留 $|\widehat a(k)|\ge X^{7/8}$ 的频率，用 $S(n)$ 表示保留部分的逆变换卷积。Parseval 给出 $\sum_n|R(n)-S(n)|^2\le2X^{11/4}$，因而误差达到 $X^{15/16}/2$ 的余数至多 $8X^{7/8}$ 个。这里 $R$ 按群卷积延拓，原目标上没有回绕。若能证明 $\Re S(n)<X^{15/16}$ 的目标仅有幂次少，就能推出整题。这条有号下界比存在一组见证更强，仍然开放。[完整拆分](../public/8185.md)

**尺度归约。** $W_t=(t+\lfloor t/2\rfloor,2t]$。当 $X\ge40$，取 $t=\lceil5X/8\rceil,\lceil3X/4\rceil,X$，三个 $W_t$ 覆盖 $[X,2X]$。若右窗对所有充分大尺度成立，母窗可保留同一省幂指数，常数至多乘三。[纸面端点](../goldbach-chen-39ed/队员进展/队长-尺度重数与原窗.md) · [整数引理稿](../goldbach-chen-39ed/队员进展/队长-尺度重数与原窗.lean)。归档时没有本轮重编记录。

## 五、失败的检验和可复用的反例

- [六条件有号判据](../goldbach-chen-39ed/Chen39AllCompanionScores.md)可以在单个表示上识别真伪。把它用于大尺度下界，仍要估计所有候选的有号总和。
- [四因子切换](../goldbach-chen-39ed/Chen39FourFactorSwitch.md)在所指定的分段权和参数下，逐点取绝对值的代价至少为该稿记号中的 $C+0.19P$。这排除了这一种误差处理办法。
- [联合费马反例](../goldbach-chen-39ed/Chen39JointFermat.md)取 $n=1500000000466$，$p=658636756469$，$q=841363243997$。$p+2=977\cdot674142023$。$q$ 与 $q+6$ 都为素数，$(q+8)/5$ 也是素数。四项联合模幂通过，但 $q+2=47\cdot44101\cdot405917$。它反驳了联合检验的充分性，未反驳 39ed。
- [边际计数反例](../goldbach-chen-39ed/Chen39MarginalCounterexample.lean)、[四根短除数校准](../goldbach-chen-39ed/four-root-sol/TaggedVShortDivisorCalibration.md)、[有限样本](../goldbach-chen-39ed/four-root-sol/marked-p12-finite/README.md)和[四次根同时误收](../goldbach-chen-39ed/队员进展/队长-四分之一次根的同时误收.md)从不同角度说明共同见证的必要性。

## 六、精确计算的边界

| 实验 | 记录的结果 | 核对方式 |
| --- | --- | --- |
| $4\le n\le20,000,000,000$，模六余四 | 总计 3,333,333,333 个目标，最后一个为 19,999,999,996。$R(4)=0$，$R(226)=1$，$R(10)=2$，其余 $R(n)\ge3$ | [独立的两套 C++ 实现](../goldbach-chen-39ed/finite-recheck/TwentyBillionFullPrefix.md)。三组以上按饱和计数，无法读出这些目标的精确总重数 |
| $100,000,000\le X\le101,000,000$ 的共同右窗 | 限定 $84,166,667\le q\le87,499,992$，对 $150,000,004\le n\le202,000,000$ 的 8,666,667 个候选逐一计数。共 1,403,538,407 组，最少十组，唯一最小值在 $n=165,654,106$ | [两种整数判定和极值复核](../goldbach-chen-39ed/Chen39LogSparseTrueLeft.md) |
| 256 位与 1024 位样本 | 前一组 17,500 个连续候选各有三枚已登记右端。后一组 1,750 个预定候选中 1,520 个有记录，其中 836 个至少三组 | [表格与核验范围](../evidence/small-right/README.md)。后一组未扫完，表中未出现的目标不能记作无解 |

原始材料里还有若干同题变式和探索，例如除数换序、两频率相关、Hecke 判据、Euler–Jacobi 检验、最小右端与进程、多重集和等差构型。见[分支索引](INDEX.md)。这些方向都保留各自假设，没有据此宣称 39ed 已得证。

