# 39ed 的跨尺度归约与右端点供给

记 \(W_X=[X+\lfloor X/2\rfloor+1,2X]\cap\mathbb N\)，\(L=\log X\)，\(V=1+\log\log X\)。真右端点指 \(q,q+6\) 都是陈素数，两个加二移位的素因子均按重数计数。

## 三条尺度序列足以恢复冻结题

相同的节省指数 \(\delta\) 可用于三个等价表述。第一，在每个充分大的 \(X\) 的 \(W_X\) 内控制失败数。第二，累计控制不超过 \(N\) 的失败数。第三，只在 \(X=9\cdot2^k,12\cdot2^k,16\cdot2^k\) 三条尺度序列上控制原窗内的失败数。转换时常数可以调整。[Lean 源码](Chen39ScaleBridge.lean)

对任意正整数 \(M\)，三个原窗 \(W_{9M},W_{12M},W_{16M}\) 覆盖 \((16M,32M]\)。后两个窗的左界分别为 \(18M+1,24M+1\)，恰接前一个窗的右界。用 \(M=2^k\) 分解累计区间，误差是公比 \(2^{1-\delta}>1\) 的几何级数。反向则把原窗嵌入不超过 \(2X\) 的前缀。

只测 \(X=2^k\) 会漏掉 \((2\cdot2^k,3\cdot2^k]\)。`dyadicBlind` 只收录模 6 余 4 的未覆盖整数。在每个单网格窗上计数都是零，到 \(3\cdot2^k\) 为止至少有 \(\lfloor 2^k/6\rfloor\) 个。这个反例针对任意失败谓词的跨尺度推理。原题的数论失败谓词仍是单独的估计对象。[形式化反例](Chen39ScaleBridge.lean)

## 冻结题会迫使两类真右端点有定量供给

假设冻结题成立。选择任意给定的模数 \(d>0\)，满足 \(\gcd(d,30)=1\)，给定目标余数 \(a\bmod d\) 和下端 \(B\)。固定这些量时，每个充分大的 \(X\) 都至少有两个不同的 \(r\in\{11,17,23\}\)，每个类内满足下列条件的 \(q\) 都有 \(\gg_d L^2/V\) 个。

- \(B<q\le2X\)，且 \(q,q+6\) 都是陈素数。
- \(q\equiv r\pmod{30}\)。
- 对每个素数 \(\ell\mid d\)，都有 \(q\not\equiv a\pmod\ell\)。

`frozen_requires_two_residue_classes_uniform` 允许在同一尺度上改变 \(d,a,B\)。令 \(H\) 为 \(\{0,\ldots,5\}\)、\(d\) 的不同素因子以及 \(q\le B\) 的真右端点的并集基数。若 \(960KdVH\le L^2\)，这两个类各至少提供 \(L^2/(1920KdV)\) 个所需的真右端点。\(K\ge1\) 取自已形式化的普通陈素数累计上界。固定 \(B\) 时，纸面推论允许 \(d\ll_B L^2/V^2\)，因为 \(H\le6+\omega(d)+\#\{q\le B:q\text{ 为真右端点}\}\) 且 \(\omega(d)\le\log d/\log 2\)。当 \(d=1\) 时也可取 \(B\) 大至 \(cL^2/V\)，其中 \(c>0\) 足够小。[真端点供给定理](Chen39RightResidueSupply.lean) · [所用累计上界](../../tools/Chen39ThirdNecessary.lean)

对每个待排除余数 \(r=11,17,23\)，取 \(n\equiv r+5\pmod{30}\) 且 \(n\equiv a\pmod d\) 的目标。若两个加数都大于 5，真右端的模 30 余数属于 \(\{11,17,23\}\)，而 \(q\equiv r\pmod{30}\) 会使素数 \(p=n-q\) 被 5 整除。若 \(q\equiv a\pmod\ell\) 且 \(\ell\mid d\)，则 \(p\) 必须等于 \(\ell\)，这类 \(p\) 已经计入 \(H\)。每个候选右端或小加数至多覆盖与一个陈素数平移同样多的目标。冻结估计让这条目标数列有 \(\gg X/d\) 个真成功，因此剩余的两个余数类中必须有一个供给量达到上述阈值。再排除已找到的余数，就得到第二个类。[有限容量不等式](Chen39RightResidueSupply.lean)

取 \(n\equiv16\pmod{30}\) 时，\(q\equiv17\pmod{30}\) 强制 \((q+8)/5\) 为素数，\(q\equiv23\pmod{30}\) 强制 \((q+2)/5\) 为素数。每个情况都需要右侧三枚指定素数，另一加二移位仍要满足重数计的二素因子限制。上述定量供给是冻结题的必要条件。仍缺真右端点在原目标卷积中的充分分布估计。[模 5 化简](../fast-sol/归约与核验.md)

## 现有数论输入的范围

Grimmelt–Teräväinen v2 的定理 1.1 给两枚陈素数相加的幂次例外上界。分别应用于 \(n,n+6\) 能得到两组表示，公式没有约束两组表示的某个加数相等。Bienvenu–Shao–Teräväinen 的定理 1.1 要求有限复杂度，\(q\) 与 \(q+6\) 这两个仿射式的线性部分相同。Polymath8b 的定理 1.4 在 GEH 下给 \(H_1\le6\) 和任意可容许三元组中至少两个素数，允许不同的间距。Bin Chen 的小间隔结果也允许随见证选择间距，且平移的素因子个数上界大于 2。[Grimmelt–Teräväinen](https://arxiv.org/html/2508.16400v2) · [Bienvenu–Shao–Teräväinen](https://arxiv.org/html/2106.09001v2) · [Polymath8b](https://arxiv.org/abs/1407.4897) · [Bin Chen](https://arxiv.org/abs/2402.00748v2)

Li Zhu 的定理 1.1 控制 \(q+6\) 至多 11 个素因子时的累计数。Zheng 的应用使 \(q+6\) 的最大素因子在无穷多个陈素数处超过 \(q^{0.217}\)。固定 \(q+6\) 也为素数这一约束仍待证明。Akeno 的论文研究多种 Goldbach 分布与小间隔性质，分别涉及有界和数误差或允许可变间距。[Li Zhu](https://doi.org/10.1142/S1793042125500071) · [Zheng](https://arxiv.org/abs/2512.22798) · [Akeno 2025](https://arxiv.org/html/2508.02769v3) · [Akeno 2026](https://arxiv.org/html/2606.29559v1)

即使先按模 30 匹配，普通陈素数指示函数乘以标量 \(\lambda\ge(\log X)^{-A}\) 后，固定 \(A>0\) 时仍有一个模 7 的大 Fourier 误差。在 \(q\equiv11\pmod{30}\) 的类中，右半窗内 \(q\equiv71\pmod{210}\) 的普通陈素数有 \(\gg X/\log^2X\) 个，因为 \(71(71+2)\) 与 210 互素。该子类所有 \(q+6\) 都是大于 7 的 7 的倍数。在原窗内，若 \(f\) 是这个模 30 类中普通陈素数的指示函数，\(g\) 支撑于真右端点，那么模 7 余 1 的 \((g-\lambda f)\) 质量绝对值至少为 \(\lambda cX/\log^2X\)。模 7 的离散 Fourier 反演使七个频率中的最大误差至少达到该值。模 30 余 17 的类可用 197 模 210 作同样检验。这是纸面推导，子类的陈素数下界已编译。[等差数列中的普通陈素数下界](../fast-sol/ChenSeventeenProgressions.lean)

## 复验

从 `goldbach-two-sol-1130/lean` 运行。`Chen39ScaleBridge.lean` 只导入 Mathlib。`Chen39RightResidueSupply.lean` 导入 `Chen39ThirdNecessary`，可使用现有编译工程中的 `.olean`，或使用 `tools/audit39public` 已核验的本地模块。冻结题型从 `desk39.statement` 原样送给 Lean，三网格等价和端点定理输入均匹配。Lean 4.36.0 编译退出 0。主结论的公理依赖为 `propext`、`Classical.choice`、`Quot.sound`。

```powershell
$env:LEAN_NUM_THREADS = '2'
$env:LEAN_PATH = 'tools\audit39public;' + $env:LEAN_PATH
$source = 'goldbach-chen-39ed\normal-sol'
$audit = Join-Path $env:TEMP 'chen39-sol-endpoints-audit'
New-Item -ItemType Directory -Force -Path $audit | Out-Null
foreach ($name in @('Chen39ScaleBridge', 'Chen39RightResidueSupply')) {
  lake env lean -DautoImplicit=false -DwarningAsError=true -R $source -o (Join-Path $audit "$name.olean") (Join-Path $source "$name.lean")
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
$env:LEAN_PATH = "$audit;" + $env:LEAN_PATH
$statement = (Get-Content -LiteralPath 'tools\audit39public\desk39.statement' -Raw).Trim()
$OutputEncoding = [System.Text.UTF8Encoding]::new($false)
@"
import Chen39ScaleBridge
import Chen39RightResidueSupply
open scoped Classical
open Sol39ChenObstruction Chen39ScaleBridge
example : ($statement) ↔ FrozenClaim := Iff.rfl
example : ($statement) ↔ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ PowerThreeScales failure (1 - δ) :=
  frozen_iff_three_scales
#check fun (h : ($statement)) => Chen39RightResidueSupply.frozen_requires_two_residue_classes_uniform h
#print axioms Chen39ScaleBridge.frozen_iff_three_scales
#print axioms Chen39ScaleBridge.dyadic_blind_prefix_lower
#print axioms Chen39RightResidueSupply.frozen_requires_two_residue_classes_uniform
"@ | lake env lean -DautoImplicit=false -DwarningAsError=true --stdin
```
