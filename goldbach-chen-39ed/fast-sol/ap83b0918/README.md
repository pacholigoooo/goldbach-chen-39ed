# 83b0918 在 39ed 模五两支中的应用

## 固定提交复编

上游提交是 `75740829da384ed4c35c28b6f2798fcf17ae2e19`。下面两份源码从该提交直接取出，SHA-256 与官网受信索引一致。[上游任务文件](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/Cuts/Task83b0918ec06adfbe3b67046d.lean) · [受信索引](https://www.goldbach.tech/verified-imports.json)

| 模块 | 源码 SHA-256 |
| --- | --- |
| `Conjectures.Cuts.Task83b0918ec06adfbe3b67046d` | `fdabf2ca4ed4ce6ab8526d6beb8439f9718628156d5d38520aac4e0e35ec215f` |
| `Conjectures.Goldbach.FrontierGrhMediumZones` | `c1672f00730f7fe194dda0e9a11dcc0e23cea60488902daa4ed3f9b0047ca852` |

在 `goldbach-two-sol-1130\lean` 的现有 RH 环境，用 Lean 4.36.0 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 重新生成了这两份模块的 olean。该工作树与指定提交的 GRH 来源 Git 树对象同为 `8e5673083e5d0871e08976a3c06ea925e80ada3b`，相关文件在工作树中无修改。工具链、Mathlib manifest 与 Lake 配置在统一行尾后均相同。上游依赖保留原有的 linter 和弃用警告，编译时允许警告。应用源码以 `warningAsError=true` 编译。

把 `goldbach-chen-39ed\fast-sol\ap83b0918\olean` 加到该 RH 环境的 `LEAN_PATH` 首位即可导入。

```lean
import Chen39ModFiveAP83
import Chen39ModFiveAP83Physical
import Chen39ModFiveAP83Correlation

#check Chen39ModFiveAP83.modulus_five_window
#check Chen39ModFiveAP83.modulus_five_window_from_main
#check Chen39ModFiveAP83.physical_minor_sup_from_main
#check Chen39ModFiveAP83.physical_coefficient_energy
#check Chen39ModFiveAP83.two_gap_six_formulas
#check Chen39ModFiveAP83.minor_lag_energy
#check Chen39ModFiveAP83.physical_minor_lag_energy
```

现有 RH 目录中复编的 PowerShell 命令如下。若 Lean 4.36.0 尚未加入当前 PATH，先使用该 RH 环境原先配置的 Lean 4.36.0 发行版。

```powershell
Set-Location -LiteralPath 'goldbach-two-sol-1130\lean'
$shell83 = (Get-Process -Id $PID).Path
$run83 = @'
$ErrorActionPreference = 'Stop'
$base83 = 'goldbach-chen-39ed\fast-sol\ap83b0918'
$source83 = Join-Path $base83 'source'
$output83 = Join-Path $base83 'olean'
$env:LEAN_PATH = $output83 + ';' + $env:LEAN_PATH
$env:LEAN_NUM_THREADS = '2'
$args83 = @('-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
            '-DmaxHeartbeats=4000000', '-R', $source83)
$upstream83 = @('Conjectures/Goldbach/FrontierGrhMediumZones',
                'Conjectures/Cuts/Task83b0918ec06adfbe3b67046d')
foreach ($module83 in $upstream83) {
  $olean83 = Join-Path $output83 "$module83.olean"
  New-Item -ItemType Directory -Force -Path (Split-Path -Parent $olean83) | Out-Null
  lean @args83 -DwarningAsError=false -o $olean83 `
    (Join-Path $source83 "$module83.lean")
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
$local83 = @('Chen39ModFiveAP83', 'Chen39ModFiveAP83Physical', 'Chen39ModFiveAP83Correlation')
foreach ($module83 in $local83) {
  lean @args83 -DwarningAsError=true -o (Join-Path $output83 "$module83.olean") `
    (Join-Path $source83 "$module83.lean")
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
'@
lake env $shell83 -NoLogo -NoProfile -Command $run83
```

## 物理下标和窗口

记 \(e(x)=e^{2\pi i x}\)，\(w(m)=\mathbf 1_{m\text{ 为素数}}\log m\)。从左到右令 \(c_i=-8,-2,4\)，在相应素数级数中下标为 \(k=u-h_i\)，其中 \(h_i=2,1,0\)，模五剩余类依次为 \(2,3,4\)。对 \(u\in(L,U]\)，底端前缀减掉 \(k\le L-h_i\)，顶端包括 \(k=U-h_i\)。应用用真实数值 \(N_i(E)=5(E-h_i)+a_i\) 作定理参数，精确有 \(N_i(E)/5=E-h_i\)（自然数除法）。

| 右支 | 原右端 | 对应的整数 \(u\) 窗口 |
| --- | --- | --- |
| A | \(5u-8\) | \((\lfloor(J_0+8)/5\rfloor,\lfloor(J_1+8)/5\rfloor]\) |
| B | \(5u-2\) | \((\lfloor(J_0+2)/5\rfloor,\lfloor(J_1+2)/5\rfloor]\) |
| 同时可配对 | A、B | \((\lfloor(J_0+8)/5\rfloor,\lfloor(J_1+2)/5\rfloor]\) |

这里 \(J_0=\lfloor5X/6\rfloor\)、\(J_1=\lfloor7X/8\rfloor\)。以下取同时可配对的窗口，记 \(H=U-L=X/120+O(1)\)。每个 \(F_i(t)=\sum_{L<u\le U} w(5u+c_i)e(ut)\) 等于相应级数前缀差乘 \(e(h_i t)\)。相邻两路同一个 \(u\) 的级数下标相差 \(1\)，两路自然下标直接取同一个值只会得到差 \(1\) 的物理数值。

应用选择共同主弧 \(\mathfrak M\)，分母上界 \(Q=(\operatorname{Nat.log}_2(5U+6))^{12}\)，每条弧半宽 \(W=Q/(L-2)\)。它覆盖三个级数、六个前缀各自的主弧。故在共同小弧 \(\mathfrak m=[0,1]\setminus\mathfrak M\)，由已核验的入口，在每个充分大的 \(X\) 有 \(\sup|F_i|\le C X/\log^4 X\)，其中 \(C\) 对三路统一。物理版已吸收固定模五的 \(5\log^{48} N\le\sqrt N\) 条件。也可用显式 `Goldbach.GRH` 参数调用。

## 零滞后和移动滞后

相邻两路的乘积用 \(F_i\overline{F_j}\)。全区间的零阶 Fourier 系数是 \(\sum_{L<u\le U}w(5u+c_i)w(5u+c_j)\)，精确覆盖差六的两支。取有符号滞后 \(h\) 时，物理差为 \(6-5h\)（\(j=i+1\)）。记 \(R_{ij}(h)=\int_{\mathfrak m}F_i\overline{F_j}e(-ht)\,dt\)，对任意有限滞后集 \(S\)，有

\[
\sum_{h\in S}|R_{ij}(h)|^2
\le (\sup_{\mathfrak m}|F_i|)^2\int_0^1 |F_j(t)|^2\,dt
\le C^2(\log 4)\frac{X^3}{\log^7 X}.
\]

前一不等式是对经过小弧遮罩的乘积用 Fourier Parseval；后一不等式再用相位下标单射、\(\log^2 p\le \log X\log p\) 和 \(\theta(X)\le X\log 4\)。于是对固定 \(\varepsilon>0\)，所有整数滞后中 \(|R_{ij}(h)|>\varepsilon X\) 的至多 \(C^2(\log 4)\varepsilon^{-2}X/\log^7 X\) 个。\(h=0\) 可以落在该集合。直接 Cauchy–Schwarz 只给 \(|R_{ij}(0)|\le (\log4)X\log X\)。四阶小弧预算也不提供零滞后所需的有符号控制。

### 主弧主项的纸面推导

取已核验的 `Conjectures.Goldbach.GrhProgressionError`，同样可用 `LFunction_eq_zero_re` 实例化。对约分后的 \(a/d\)、\(d\le Q\)，按 \(u\bmod d\) 分行，就得到模 \(5d\) 的级数。互素行上的素数对数前缀误差是 \(O(\sqrt X\log^2 X)\)，统一于起讫点和 \(d\)。将 von Mangoldt 权改为真素数对数，全部非平凡素数幂的总权至多 \(O(\sqrt X\log^2 X)\)。非互素行里的素数只能整除 \(5d\)，合计权至多 \(\log(5d)\)。对每行分部求和，在 \(|\beta|\le W\) 得

\[
 F_i(a/d+\beta)=B_i(d,a)\,V(\beta)
      +O\bigl(\sqrt X\,Q^2\log^2 X\bigr),\quad
 B_i(d,a)=\frac5{\varphi(5d)}
   \sum_{\substack{r\bmod d\\(5r+c_i,5d)=1}}e(ar/d),\quad
 V(\beta)=\int_L^U e(\beta x)\,dx .
\]

误差可先写作 \(O(d\sqrt X\log^2X(1+HW)+\log(5d))\)，因为 \(HW=O(Q)\)，再换成上式。各主弧在圆周上不交，弧总长 \(O(Q^3/X)\)，而 \(|B_iV|\le 5H/4\)。因此两个级数相乘后，所有主弧的展开误差合计是 \(O(\sqrt X Q^5\log^2 X+Q^7\log^4 X)=o(X)\)。分母 \(1\) 的两段端弧按周期性拼成一条。

若 \(5\mid d\) 或 \(d\) 含平方素因子，允许剩余类在相应末级陪集上完整出现，原始加法特征在该陪集上求和为零。对平方自由且 \((d,5)=1\) 的分母，以容斥对每个素因子剔除一个根。全部真因子项因 \((a,d)=1\) 消失，只剩 \(\mu(d)e(ar_i/d)\)，其中 \(5r_i+c_i\equiv0\pmod d\)。相乘再对所有约分分子求和，得到

\[
\sum_{a\bmod d}^{*}B_i(d,a)\overline{B_j(d,a)}
=\frac{25}{16}\frac{\mu^2(d)c_d(6)}{\varphi(d)^2}
\qquad ((d,5)=1).
\]

这里 \(c_d\) 是 Ramanujan 和，利用 \(5(r_i-r_j)\equiv c_j-c_i=6\pmod d\)。主项系数对 \(d\) 绝对可和。连续 Parseval 以及 \(|V(\beta)|\le1/(\pi|\beta|)\) 给 \(\int_{-W}^W|V|^2=H+O(1/W)=H+o(X)\)。于是两支的零滞后主弧积分均为

\[
 \sigma_{5,6} H+o(X),\qquad
 \sigma_{5,6}=\frac{75}{16}
     \prod_{\ell\ \text{素数},\,\ell\ge7}
      \left(1-\frac1{(\ell-1)^2}\right)>0.
\]

因此对差六的真素数对，一个充分的缺项是 \(\Re R_{ij}(0)\ge -\sigma_{5,6}H+\delta X\)（某固定 \(\delta>0\)，对所有充分大的 \(X\)）。\(R_{ij}(0)=o(X)\) 更强，也足够。这个计算尚未加入共同素数 \(u\) 的权，或同一个 \(u\) 上随目标 \(n\) 改变的左陈素数条件。对滞后作平均所控制的是移动物理差，改变 \(n\) 本身不会移动这里的零滞后。[官仓级数误差定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/Goldbach/FrontierGrhMediumZones.lean#L5306)
