# 39ed 的精确平移审计

## 两次真正加法中共同左端的大小

令 \(N=\lfloor3X/5\rfloor\)，两端都在 \(I_N=(N,2N]\)。对原右窗 \(n\equiv4\pmod6\) 同时考察 \(n\) 和 \(n+6\)。后一目标也在同一块的校准带内。用已证 \(\kappa>0\) 以及 \(e=\kappa/8\) 的真权 \(\nu\) 和 Fourier 误差 \(u\)，Parseval 给出

\[
\sum_{T\le4N}|u*(\nu+m)(T)|^2\le N^{3-2\kappa+2e}.
\]

阈值取 \(N^{1-e}/2\)。除去两目标中任一个误差越界者，原窗最多丢 \(8X^{1-3\kappa/2}\) 个目标。每个留下的 \(n\) 和 \(n+6\) 各有至少 \(N^{1-3e}/2\) 个不同的真左陈素数，因为每个普通卷积项至多 \(N^{2e}\)。所以两份真表示的有序组合有至少 \(N^{2-3\kappa/4}/4\) 个。

指定右端差 \(6\) 恰等于两个左端 \(p,p'\) 相等。这样的组合最多 \(N\) 个。异左端组合因此至少为上述幂次主项减 \(N\)，而精确差六所占比例至多 \(4N^{-13/16}\)。这个指数使用 \(\kappa\le1/4\)，对真实数值和同一物理尺度成立。[已验同窗有序组合下界](Chen39IndependentPairAudit.lean)

加上一个模 \(d\) 的同余关系只能得到 \(p'-p=jd\)。若再要求 \(p\equiv p'\equiv5\pmod6\)，\(p'-p\) 仍可取 \(D=\operatorname{lcm}(d,6)\) 的任意允许倍数。在上半校准带 \(3N\le n,\;4(n+6)\le7(2N)\)，共同物理区间长度为 \(4N-n-6\ge N/2\)。对任意 \(40(d+1)\le N\)，每个相容左端余数在同一重叠区内确有不同的物理位置 \(p,p+D\)。这覆盖已证 \(\ll N^{1/32}\) 掩码范围。该算术位置定理未对这些位置要求陈素性。若要仅凭一个模数强制重合，需要把共同允许带压到 \(D\) 以下，或让模数超过带宽。现有掩码主项没有提供这样的短左窗。[物理位置定理](Chen39IndependentPairAudit.lean#L56) · [ChenPrescribedProgressions 的实际掩码定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/699543eacb362c94bdbd646993d3e2e702ee1109/lean/Conjectures/Goldbach/ChenPrescribedProgressions.lean)

直接截取移位 \(h=6\) 时，交叉误差 \(\sum_q u(q)\nu(q+h)\) 的傅里叶绝对值上界为 \(\|\widehat u\|_\infty\|\widehat\nu\|_1\le N^{3/2-\kappa+e}\)。在已知 \(\kappa\le1/4\) 的范围，这无法与 \(N\) 量级的主项相比。改用所有 \(h\) 的平方和只给 \(N^{3-2\kappa+2e}\)，可排除一批大误差移位，但不会排除指定的 6。下面的抽薄构造同时保留实际下筛接口，说明这里确有缺失的移位输入。

## 支撑的下筛可以保持而丢掉所有间隔六

下面为纸面论证。取已证解析块中实际的 \(\nu,m,u,v\)，其中 \(v\) 是物理筛费用。固定任意目标小损失 \(e>0\)，先用旧块的 \(a=\min(e/4,1/32)\)。旧块有 \(\nu\le N^a\) 和 \(|u|\le N^a\)。该实际费用也满足 \(|v|\le N^a\) 在所有充分大块一致成立。它由固定系数、一个对数、两式除数矩和平方指示量构成。现有 \(R=(3N)^{a/32}\) 的高度界给误差权至多 \(R^8\)，平方指示量费用至多 \(R\)。固定系数乘 \(R^9\) 仍为 \(O(N^{9a/32})=o(N^a)\)。[结构费用的 Lean 高度界](Chen39DebitHeight.lean)

对 \(q\in I_N\cup(I_N+6)\) 取独立公平位 \(\xi_q\)。在该块上令

\[
b(q)=4\nu(q)\xi_q(1-\xi_{q+6}),\qquad \Delta(q)=b(q)-\nu(q),
\]

块外取零。每个非零的 \(b(q)\) 都来自原来证实的真实陈素数，且 \(b(q)b(q+6)=0\) 逐项成立。用 \(b\) 代替 \(\nu\)，用 \(u+\Delta\) 代替 \(u\)。逐点下筛等价地同时在两边加 \(\Delta\)，所以仍成立。两个逐点高度最多加到 \(4N^a\)，最终低于 \(N^e\)。

还要控制精确参与校准的 \(\sum_q v(T-q)\Delta(q)\)，其中 \(q\le T\)。若增加模数和余数筛，只在该固定系数上乘两个指示量。对任一个这样的实系数族，改一位至多影响两个项，变化小于等于 \(8N^{2a}\)，牵涉至多 \(2N\) 位。均值为零。McDiarmid 给出阈值 \(48N^{2a}\sqrt{N\log(2N)}\) 的偏离概率至多 \(2(2N)^{-36}\)。即使同时计入 \(T\le4N\) 及所有 \(d\le N\) 的余数对，测试总数至多 \(5N^4\)。与全频率网格并界可同选一组位，使 \(\|\widehat\Delta\|_\infty\le60N^a\sqrt{N\log(2N)}\) 也成立。傅里叶上界可保留固定节省 \(\kappa/2\)。[有界差分原文](https://doi.org/10.1017/CBO9781107359949.008) · [全频率网格与常数](Chen39ZeroBoundary.md#L43)

无掩码的校准原留 \(N^{1-a}\)，现在只要求 \(N^{1-e}\)。上面的费用为 \(o(N^{1-a})\)，所以有足够余量。官仓带模 \(d\le N^{1/32}\) 的校准原留 \(N^{1-a}/d\)，对所有这些模数，扰动同时为 \(o(N^{1-a}/d)\)。把下界改成 \(N^{1-e}/d\)，仍可使用同一条逐行例外证明及其幂次模数并集。若使用对数版本，原主项至少是 \(\gg N^{1-1/32}/(1+\log(3N+1))^2\)，也足以支付这个费用，可保留一半常数。若要求原样的 \(\nu\le\log(3N)\)，将变换后的四个权都除以四。此时新真权逐点至多原真权，二次主项折损固定因子，傅里叶节省和正主项仍存在。原块支持上的所有陈真性都保持。这个构造表明，仅靠逐点下筛、傅里叶节省及模掩码校准，无法保证所选择的真权含间隔六的支撑点。完整陈素数集还可能含权支撑之外的双端。

## 其它最接近的可用估计

- UnconditionalShort 是普通素数平移 \(p+2\) 的截断 Möbius 和，截止 \(D=\lfloor X^{1/3}\rfloor\)。对任何真素数 \(u>D\)，该截断权逐项为零。即使把同样的 AP 计算重新做在六平移上，正短和也不能碰到所求右端。完整 Mangoldt 的长部分须另有有符号下界，再去掉真素数幂。[已验短和真实声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/699543eacb362c94bdbd646993d3e2e702ee1109/lean/Conjectures/TwinPrimes/UnconditionalShort.lean#L10957) · [真素数上的零短权](Chen39IndependentPairAudit.lean)
- FifthRootRoughPrimeMass 是普通素数 \(p\) 的 \(p+2\) 第五根粗糙性。RoughWindowPrimeExtraction 和已验平衡半素损失则用半平方根阈值。后者能排掉真正平方根附近的半素数，无法排掉第五根到平方根之间的所有小因子。ChenPairAdmissibleShifts 可选 \(k=6\)，但结论对 \(q+6\) 仅给 P₂，且这只用到右端一次平移。ChenForcedThree 移去固定的 3 后仍允许商为 P₂，素因子预算没有把商推到素数。[第五根正质量](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/699543eacb362c94bdbd646993d3e2e702ee1109/lean/Conjectures/TwinPrimes/FifthRootRoughPrimeMass.lean#L632) · [两个独立移位的陈筛](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/699543eacb362c94bdbd646993d3e2e702ee1109/lean/Conjectures/Goldbach/ChenPairAdmissibleShifts.lean#L5831)
- 固定六移位中，Li Zhu 定理 1.1 给至少 \(\gg x/\log^3 x\) 个 \(p\le x\)，其中 \(p\) 真素，\(\Omega(p+2)\le2\) 且 \(\Omega(p+6)\le11\)，改进 Cai 的 14 和 Heath-Brown–Li 的 76。Zheng 定理 1.3 则给实际陈素数 \(p\) 的 \(P^+(p+6)>p^{0.217}\) 无限族。这些结论允许 \(p+6\) 为合数，且未约束 \(p+8\) 的因子数。Grimmelt–Teräväinen 的双陈加法模型沿加法总和重排两筛误差，未估计同一个变量上的平移乘积。[Li Zhu 定理 1.1](https://doi.org/10.1142/S1793042125500071) · [Cai 定理 1](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=2) · [Zheng 定理 1.3](https://arxiv.org/pdf/2512.22798#page=4) · [Grimmelt–Teräväinen 定理 1.1](https://arxiv.org/pdf/2508.16400#page=2)

## 共同例外外的真表示可以强制 \(q+6\) 为合数

官仓的单行界在 \(d\le N^{1/32}\) 下统一。取 \(N=\lfloor3X/5\rfloor\)。先合并同一模数的 \(d^2\) 个行，使基数至多 \(4d^4X^{1-3\kappa/2}\)，再对所有 \(d\le X^\theta\) 合并。取 \(\theta=\min(\kappa/16,1/64)\) 后，所有模数和行共用大小至多 \(4X^{1-\kappa}\) 的例外集。每个合式行给真陈 \(p,q\) 和精确 \(p+q=n\)。[Lean 共同例外集](ChenPowerRows.lean#L173)

取 \(\rho=\min(\theta/8,\kappa/4)\) 和 Bertrand 素数 \(X^{2\rho}<r\le2X^{2\rho}\)。对于每个 \(d\le X^\rho\)，\(r>d\)，且 \(dr^2\le X^\theta\)。在原合式行上加 \(q\equiv2r-6\pmod{r^2}\)。因为 \(q\equiv-6\pmod r\)，合式性只另需 \(r\nmid n+6,n+8\)。模 \(r^2\) 的选取还保证 \(q\ge2r-6\)，所以 \(r\mid q+6\) 且 \(r<q+6\)。对 \(r\mid n+6\) 或 \(r\mid n+8\) 的目标，以各自的整商作单射，加上原共同例外后至多丢 \(12X^{1-\rho}\) 个目标。[Lean 同窗合数余数行](ChenPowerRowsComposite.lean)

这一细化保持原行模 \(d\) 的条件。若 \(d\) 包含粗糙性所用的模数，\(q+6\) 的新因子 \(r\) 已超过该小素数截断，原来 \(q+6\)、\(q+8\) 或其指定商的粗糙条件都保留。将原行先按二幂继续细分也保持结论，只需最后的基础模数仍不超过 \(X^\rho\)。相异的右余数给相异的真 \(q\)，所以同一真窗内可以有多项式多个满足小素数条件的实际污染项。原任务仍需从这类粗糙表示中独立提取 \(q+6\) 真素和 \(q+8\) 的因子预算。
