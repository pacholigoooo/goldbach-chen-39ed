# 39ed 的官仓一维 Rosser 接口

## 已编译的真素余因子接口

对 \(y<\ell<z\) 的素数取一个大素数带，实际使用 \(y\ge7\)。令 \(U\) 是 \(u\) 的有限支撑，\(a(u)\ge0\) 是任意权，\(M\ge0\) 是预期未筛总量。核实例取 \(t=5u-2\) 作为有限筛的自变量，并用
\[
 \nu(d)=\frac1{\varphi(d)},\qquad
 R_d=\sum_{u\in U,\ d\mid 5u-2}a(u)-\frac{M}{\varphi(d)}.
\]
对 \(d>0\) 且 \((d,10)=1\)，\(d\mid5u-2\) 在 \(u\ge1\) 上恰好对应一个约化类。这条是逐模恒等式。区间局部乘积界使用官仓 \(1/\varphi(\ell)=1/(\ell-1)\) 的已验乘积定理，常数独立于有限支撑、权、\(M\) 和上下端点。低素数权可以是 \(\Lambda_{\mathbb P}(u)U_0(u)\) 或 \(\Lambda_{\mathbb P}(u)\Delta(u)\)，分别保留非负性。 [核实例、局部乘积界与实余项](Chen39LinearSieveAudit.lean#L63) · [唯一约化类](Chen39LinearSieveAuditNear.lean#L127)

对充分大的整数 \(\mathrm{base}\)，取 \(z=\mathrm{base}^5,\ D=\mathrm{base}^{11}\)。已编译接口 \(\mathrm{cofactor\_band\_lower\_at\_eleven\_fifths}\) 给出
\[
 \sum_{\substack{u\in U\\(5u-2,P)=1}}a(u)
 \ \ge\ c\, M\prod_{\ell\mid P}(1-\nu(\ell))
      -\sum_{\substack{d\mid P\\d<D}}|R_d|
\]
其中 \(c>0\) 为绝对常数，\(P\) 是筛带素数的积。实际下筛 Rosser 权绝对值至多 \(1\)，每个非零项的除数 \(d<D\)。若 \(\mathrm{base}=\lfloor X^{21/500}\rfloor\)，则 \(D\le X^{231/500}\)，而 \(z^5>X\) 最终成立。前置小筛若已排除 \(\ell\le y\mid t\)，这里的存活 \(0<t\le X\) 就是 \(P_4\)，按重数最多四个素因子。要得到原窗逐行的解析下界，仍要向这个有限接口提供保留小筛权后的联合 AP 余项。 [有限下筛和支撑](Chen39LinearSieveAudit.lean#L131) · [整数半径与筛级](Chen39LinearSieveAuditNear.lean#L250) · [\(P_4\) 的重数提取](Chen39LinearSieveAuditNear.lean#L109)

## 源假设与量词审计

- 官仓 \(\mathrm{RoughFifthSieve.fixedLowerDensity}\) 的唯一实质输入是 \(K\ge2\) 及对 \(S\) 的 \(\mathrm{HasDimensionOneLocalProductBound}(S,K)\)。它先给 \(c,D_0\)，随后统一处理 \(D\ge D_0\) 和每个符合条件的 \(\mathrm{BoundingSieve}\)。一般 Suzuki 层定理另有 \(\mathrm{Section13HatSourceContract}\)、\(\mathrm{SuzukiClaim145SourceParameters}\) 以及 \(s\le\mathrm{sourceSigma}(D,d)\)。固定参数证明用 \(\mathrm{jr1965Section13HatSourceContract}\) 和 \((d,\Delta,\Theta)=(16,1/2,7)\) 消去前两者，再用最终固定深度和适应深度统一余项消去最后一项。该下筛无需额外的素数族、原始特征或极限假设。 [原固定筛](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/RoughFifthMass.lean#L36201) · [一般下比](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/RoughFifthMass.lean#L33330) · [误差统一趋零](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/RoughFifthMass.lean#L35977)
- 上述机制也给出每个固定 \(2<s\le4\) 的正下比。在这个范围 \(f(s)=A\log(s-1)/s\) 且 \(A\ge3\)，故 \(f(s)\ge(s-2)/4\)。新 Lean 接口以 \((s-2)/8\) 给实际有限 cofactor 下界，\(z=\lceil D^{1/s}\rceil\)，余项仍为真实 \(\sum_{d<D}|R_d|\)。这里的充分大阈值可依赖 \(s\)，所以不能据此直接令 \(s=s(X)\downarrow2\)。 [任意固定深度及原始比较](Chen39LinearSieveAuditNear.lean#L21) · [带余项的 cofactor 下界](Chen39LinearSieveAuditNear.lean#L154)
- \(\mathrm{BalancedThreeFactorGap}\) 内的 \(\mathrm{TH8000Amplitude.lower\_at\_four}\) 和 \(\mathrm{CentralUpperSieve.upper\_at\_two}\) 已填入全部 source 与极限条件。两条的系数分别是 \(f(4)-\varepsilon=e^\gamma\log(3)/2-\varepsilon\) 和 \(F(2)+\varepsilon=e^\gamma+\varepsilon\)。\(\mathrm{GoldbachFixedLinearSieve.community\_lower\_at\_four}\)、\(\mathrm{community\_upper\_at\_two}\) 把主项比较包装成有限支撑余项界，筛级分别为 \(z^4,z^2\)。原 Balanced 最终定理关于短窗里的平衡素数对，当前接入用的是上述通用的中段。 [下筛](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/BalancedThreeFactorGap.lean#L17058) · [上筛](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/BalancedThreeFactorGap.lean#L17851) · [有限上下筛](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/BalancedThreeFactorGap.lean#L18653)
- \(\mathrm{BinaryShiftThirteen}\) 内的 \(\mathrm{agM.aYc}\) 有无条件的通用实参数上比。对固定 \(K>1,\varepsilon>0\)，最终所有 \(z\)、所有满足局部乘积估计且支撑素数 \(\le z\) 的 \(S\)，取 \(s=\log\Delta/\log z\in[3/2,4]\)，得到 \(\mathrm{level}=\lfloor\Delta\rfloor+1\) 的上比 \(F(s)+\varepsilon\)。\(3/2\le s\le3\) 时 \(F(s)=2e^\gamma/s\)。源条件在定理内由同一已构造的 hat source 提供。该区间不包含所有原始罚素行的筛深，例如下面的最小值为 \(24/23\)。其最终二进制移位命题本身未用于 39ed。 [精确上比类型](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/BinaryShiftThirteen.lean#L6552) · [无条件封装](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/BinaryShiftThirteen.lean#L7940)

## 只用 \(s=4,2\) 的 Richert 净余量

取 \(a=23/200,\ b=17/50,\ \theta=23/50=4a\)。下筛取 \(z=\lfloor X^a\rfloor\) 与 \(D_1=z^4\)。在罚素 \(r\in[z,X^b)\) 一行，若 \(\log r/\log X\in[\beta_i,\beta_{i+1})\)，将上筛半径放宽为
\[
 Z_i=\left\lfloor X^{\min(a,(\theta-\beta_{i+1})/2)}\right\rfloor.
\]
则 \(r Z_i^2\le X^\theta\)，且 \(Z_i\le z\)。可直接以固定 \(s=2\) 的上筛取代对各行的连续 \(F((\theta-\beta)/a)\) 估计。\(r\) 大于其上筛的活动素数，每个绝对 AP 余项只被 \(O(1)\) 个可能的罚素标签重计。固定网格内的取整和端点项可并入渐近误差。

以 \(e^\gamma/2\) 归一，Mertens 将高带局部积的比化为 \(\log z/\log Z_i\)，上筛惩罚因子因此为 \(\max\{2,\theta/(\theta-\beta_{i+1})\}\)。连续的较小因子 \(\theta/(\theta-\beta)\) 给出原积分
\[
 B=\log(68/23)-(6/17)\log(23/8).
\]
用 \(2\) 替代它只在 \(\beta\in[a,2a]\) 增加积分，增量至多
\[
 \left(2-\frac43\right)(1-a/b)\log 2=(15/34)\log 2.
\]
在 \([a,b]\) 取 \(2000\) 个区间，最大值函数的 Lipschitz 常数小于 \(32\)，所以换成右端的误差小于 \(32(b-a)\log(b/a)/2000<1/100\)。对低筛缺口 \(\Delta\)，也用固定 \(s=2\) 在原半径 \(z\) 上上筛，归一化费至多 \(2/250\)。于是
\[
 \log 3-B-(15/34)\log2-1/100-2/250>0.
\]
在足够大的尺度，筛系数中的 \(\varepsilon\)、取整和 AP 误差可小于余量。正 Richert 权在平方自由的 \(0<t\le X\) 上推出 \(t\) 为 \(P_3\)，并保留先前的小筛条件。这里的逐式加权 BV 与完整卷积下界仍由独立的供给模块接入。 [Lean 数值余量](Chen39LinearSieveAuditNear.lean#L225) · [Richert 点态提取](Chen39CofactorRichert.lean#L54)

## 编译范围

两个 \(\mathrm{Chen39LinearSieveAudit}\) 源文件用 Lean 4.36.0、\(\mathrm{autoImplicit=false}\)、\(\mathrm{warningAsError=true}\) 逐个编译。输出在 \(\mathrm{fast\mbox{-}sol/.build}\)。Balanced 的指定上下筛及有限包装源码片段和 Binary 的通用上筛源码片段另在 \(\mathrm{.build/linear\mbox{-}audit\mbox{-}upstream}\) 严格重编，只替换了旧的条件改写名、一个未显式使用的局部名称和与摘录无关的外层 section 结束符。有限带、一般固定深度、唯一约化类、Balanced 指定接口及 Binary 通用上筛的公理核验均为 \(\{\mathrm{propext},\mathrm{Classical.choice},\mathrm{Quot.sound}\}\)。
