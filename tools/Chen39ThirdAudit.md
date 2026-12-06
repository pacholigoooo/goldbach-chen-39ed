# 39ed 的陈素数计数与主分支核查

## 已形式化的必要条件

令 \(Q(Y)\) 为 \(q\le Y\) 中满足下列任一组条件的不同整数个数，\(a\) 为非负整数，\(\Omega\) 按重数计素因子。

- \(q=30a+17\)，\(q,q+6,6a+5\) 均为素数，且 \(\Omega(q+2)\le2\)。
- \(q=30a+23\)，\(q,q+6,6a+5\) 均为素数，且 \(\Omega(q+8)\le2\)。

假定冻结题 39ed 成立，则存在 \(K>0\) 与 \(X_0\)，使得每个整数 \(X\ge X_0\) 都满足

\[
(\log X)^2\ \le\ K(1+\log\log X)\,Q(2X).
\]

原题的目标区间为 \((\lfloor3X/2\rfloor,2X]\)，上式计数截至 \(2X\) 的累计右端点。两族按 \(q\bmod 30\) 不交，下界适用于合计。整个蕴含只把冻结命题作为假设。见 [frozen_lifted_log_sq_over_loglog](Chen39ThirdNecessary.lean#L234) 和 [冻结表述与局部定义的对应](../goldbach-chen-39ed/RightWindowHits.lean#L23)。

### 证明


\[
X/240\ \le\ B(2X)\,(6+Q(2X)).
\]

旧的素数容量给 \(\gg\log X\)，第一坐标按陈素数 \(B(2X)\) 计数后可进一步提高。有限包含与加数交换见 [Chen39ThirdCapacity.lean](Chen39ThirdCapacity.lean#L16)。

对 \(p\le N\) 的陈素数，先去掉可能的 \(p=2\) 和 \(p+2\) 为素数的支路。余下每个 \(p\) 都有 \(p+2=rs\)，其中 \(r,s\) 为奇素数且 \(r\le s\)，故 \(r\le\sqrt{N+2}\)。若 \(s\le L\)，至多 \(L^2\) 个候选。对 \(s>L\)，令 \(Z=\lfloor(N+2)/r\rfloor\)。原库的 `CofactorTwoLinearSieve` 对每个奇素数 \(r\) 同时给出 \((Y,2Y]\) 上 \(s\) 与 \(rs-2\) 皆素的上界 \(CY/(\log Y)^2\)。累加 \(Y\ge L\) 的二倍窗口，得到 \((L,Z]\) 上界 \(2CZ/(\log L)^2\)。这里保留了 \(r=s\) 的平方支路。固定截断的显式不等式见 [Chen39ThirdChenUpper.lean](Chen39ThirdChenUpper.lean#L157)。

\(p,p+2\) 均素的支路使用同一公开 Selberg 核在 \(r=1\) 的特化。把较大的素数记为 \(s\)，在 \(Y<s\le2Y\)、\(Y\ge2\) 时自然数减法 \(s-2\) 与整数减法一致。单独计入 \(s=Y+1,Y+2\) 后，两枚素数都大于筛截点 \(y\le Y\)。原模 \(d\) 余项计数给 \(O(\nu(d))\)，原筛权和分母估计得对充分大的整数 \(Y\)

\[
\#\{Y<s\le2Y:s,s-2\text{ 均素}\}\,(\log Y)^2\le4114Y .
\]

该上界独立于 GRH 或任何素数对下界。见 [Chen39ThirdTwinUpper.lean](Chen39ThirdTwinUpper.lean#L106)。

`ChenSquareSample.RoughModel.prime_product_band` 在低截点取 \(0\)，给欧拉积 \(P(Z)=\prod_{r\le Z,\ r\ \mathrm{prime}}(1-1/r)^{-1}\le C_1(1+\log(Z+1))\)。由 \(-\log(1-1/r)\ge1/r\)，取对数得到 \(\sum_{r\le Z}1/r\ll1+\log\log Z\)。纸面上可取 \(L=\lfloor X^{1/4}\rfloor\)。Lean 直接复用已验 `CentralSelberg.scales2` 提供的较小截断，满足 \(\log X\le64\log L\) 和 \((1+L+L^2)(\log X)^2\le54X\)，足以推出 \(B(2X)(\log X)^2\le K_1 X(1+\log\log X)\)。代回容量式后，\(Q(2X)\) 最终至少为 6，故可把 \(6+Q(2X)\) 吸收为 \(2Q(2X)\)。见 [Chen39ThirdNecessary.lean](Chen39ThirdNecessary.lean#L130)。

### Lean 复验

四个新文件均以项目锁定的 Lean 4.36.0 编译通过。编译工作目录为 `goldbach-two-sol-1130/lean`，从已验 `RightWindowHits`、`CofactorTwoLinearSieve` 与 `Taskbce67d4a088a33fc40a0cd0d` 的 `.olean` 出发。

```powershell
$env:LEAN_NUM_THREADS='2'
foreach ($module in @('Chen39ThirdCapacity','Chen39ThirdChenUpper','Chen39ThirdTwinUpper','Chen39ThirdNecessary')) {
  lake env lean -R 'tools' -o ".lake/build/lib/lean/$module.olean" "tools\$module.lean"
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
@'
import Chen39ThirdNecessary
#print axioms Chen39Third.chen_capacity_estimate
#print axioms Chen39Third.frozen_lifted_log_sq_over_loglog
'@ | lake env lean --stdin
```

最终两个声明的公理审计均只返回 `propext`、`Classical.choice`、`Quot.sound`。

## 直接证明的公开来源

从公共 Git 获取了完整主分支快照 `767c5506c9f1f444f15febeaa72b4c5cf7ebdb44`，提交时间为北京时间 2026 年 12 月 1 日 23:30:27。逐项审阅直接候选与固定间距相关声明后，未找到可提供所需真右端点的定理。最后六次提交中的 Lean 新增为两个小模数有限区间估计、两个 GRH 下的十一二幂加两素数定理及一个谱算子断言的反证。见 [主分支快照](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/767c5506c9f1f444f15febeaa72b4c5cf7ebdb44)。

- `ChenPairAdmissibleShifts` 给 \(p,q\) 真素数及两个指定平移的 \(\Omega\le2\)，并不控制同一个 \(q\) 对应两个不同平移。`ChenForcedThree` 允许从 \(p+2\) 中移去一个 3 再计素因子，结论仍是两个加数的表示。[ChenPairAdmissibleShifts](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/767c5506c9f1f444f15febeaa72b4c5cf7ebdb44/lean/Conjectures/Goldbach/ChenPairAdmissibleShifts.lean) · [ChenForcedThree](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/767c5506c9f1f444f15febeaa72b4c5cf7ebdb44/lean/Conjectures/Goldbach/ChenForcedThree.lean#L43736)
- `Cut7b96…` 把真正间距 6 的供给和比较实际三素数表示的误差作为显式假设。`Cutd59d…` 的右窗假设就是冻结题。查到的同类已验任务，其统计分支为零对数节省，或指数约束令对应窗口为空，或参数假设相互矛盾。[Cut7b96…](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/767c5506c9f1f444f15febeaa72b4c5cf7ebdb44/lean/Conjectures/Cuts/Cut7b96dda1d95004bda32283b1.lean) · [Cutd59d…](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/767c5506c9f1f444f15febeaa72b4c5cf7ebdb44/lean/Conjectures/Cuts/Cutd59d597b9ec86b317d49e4d8.lean)
- Grimmelt–Teräväinen 的定理面向 \(n\equiv4\bmod6\) 的普通双陈素数加法。Li Zhu 的定理 1.1 给 \(\Omega(p+2)\le2,\ \Omega(p+6)\le11\) 的累计下界 \(\gg x/(\log x)^3\)。Zheng 的预印本保证无穷多个陈素数 \(p\) 使 \(p+6\) 含一个大于 \(p^{0.217}\) 的素因子。三个结果都缺少 \(p+6\) 必为素数的约束。[Grimmelt–Teräväinen](https://arxiv.org/abs/2508.16400v2) · [Li Zhu](https://doi.org/10.1142/S1793042125500071) · [Zheng](https://arxiv.org/abs/2512.22798)
- Polymath8b 在 GEH 下的 \(H_1\le6\) 只保证某个 \(2,4,6\) 中的间距无限出现，也没有同侧 \(\Omega\) 限制。最近的 186 形式化同样区分已验数值证书和分布输入。[Polymath8b](https://arxiv.org/abs/1407.4897) · [PrimeGaps186](https://github.com/openai/PrimeGaps186)
