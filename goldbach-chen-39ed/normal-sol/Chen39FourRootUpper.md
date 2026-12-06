# 39ed 真实右端点的四维上筛

记 \(Q(U)\) 为不超过 \(U\) 的 \(q\) 中，\(q,q+6\) 都为陈素数的个数。\(Q_{17,23}(U)\) 再限制 \(q\bmod30\in\{17,23\}\)，\(Q_{1\bmod6}(U)\) 再限制 \(q\bmod6=1\)。令 \(L=\log U\)、\(V=1+\log\log U\)。上界为

\[
Q(U)\ll UV^2L^{-4},\qquad
Q_{17,23}(U)\ll UVL^{-4},\qquad
Q_{1\bmod6}(U)\ll UL^{-4}.
\]

计数谓词直接要求 \(q,q+6\) 为素数，且 \(q+2,q+8\) 的素因子个数按重数计均至多为二。[Lean 源码](Chen39FourRootUpper.lean)

## 因子与局部根

给定 \(5\le z\) 且 \(z^2\le U\)，先计入 \(q\le z^2\) 的至多 \(z^2+1\) 个整数。对剩余真右端点，令 \(r,s\) 分别是 \(q+2,q+8\) 的最小素因子，最小因子超过 \(z\) 时记为 \(1\)。若一个最小因子不超过 \(z\)，则除去它后的商大于 \(z\)，而且按重数只含一个素因子。由此每个平移至多有一种不超过 \(z\) 的素因子值。小素因子平方仍按重数处理，若两因子都不超过 \(z\)，乘积至多 \(z^2\)。[小素因子定理](Chen39FourRootUpper.lean)

固定 \(r,s\) 后，令 \(D=\operatorname{lcm}(r,s)\)。任何非空分支都落在唯一一个模 \(D\) 余数类。并且 \(\gcd(r,s)\mid(q+8)-(q+2)=6\)，故 \(rs\le6D\)。这统一包含 \(r=s=1\) 和可能重复的非单位因子。在 \(q\equiv1\pmod6\) 上，两个移位都含因子 \(3\)，所以固定为 \(r=s=3\) 且 \(D=3\)。[有限分支的计数](Chen39FourRootUpper.lean)

忽略模 2、3 的禁根。其余素数 \(\ell\ge5\) 上，\(0,-2,-6,-8\) 四根互异，因为其非零差的绝对值只可能是 \(2,4,6,8\)。在 \(\ell\nmid D\) 时，换到 \(q=a+Dt\) 保持四根个数。忽略 \(\ell\mid D\) 的局部条件，所付代价至多为 \(\tau(D)^3\le64\)，因为任意 \(D\) 的正因子都整除 \(rs\)，最多来自 \(\{1,r\}\times\{1,s\}\) 的四种乘积。[项目的四根上筛与局部因子删除](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean)

在模 30 余 17 的分支中，\(5\mid q+8\)，所以 \(s=5\)。模 30 余 23 时，\(5\mid q+2\)，所以 \(r=5\)。在这两类中，模 5 自然作为 \(D\) 的素因子，筛时只需对其他素数使用四根计数。[模 5 分支](Chen39FourRootUpper.lean)

## 求和与余项

用 \(1-4/\ell\le(1-1/\ell)^4\) 和 \(\prod_{\ell\le z}(1-1/\ell)^{-1}\ge\log(z+1)\)，直接把密度项控制为 \(\ll(\log(z+1))^{-4}\)。在一个 \(r,s\) 分支中，四维筛给出的上界为

\[
\frac{786432\,U}{rs\,\log^4(z+1)}+z^{2080}.
\]

窗的商区间满足 \(\lfloor U/D\rfloor+1\le2U/D\)。全体分支求和时，两个可变因子给 \((1+\sum_{\ell\le z}1/\ell)^2\)。固定一个因子时只剩一个这样的因子和，两个因子都固定时没有因子和。至多 \((z+1)^2\) 个分支，其总余项和小 \(q\) 一起至多 \(6z^{2082}\)。如果将两个模 30 分支分别筛后相加，使用 \(12z^{2082}\)。[分支求和](Chen39FourRootUpper.lean) · [素数倒数和上界](../../tools/Chen39ThirdNecessary.lean)

取 \(z=\lfloor U^{1/8192}\rfloor\)。充分大的每个 \(U\) 都有 \(z\ge5\)、\(z^2\le U\)、\(\log(z+1)\ge L/8192\)，并且 \(z^{2082}L^4\le U\)。最后一式可将两因子分别界为 \(U^{1/2}\)。同一尺度，\(1+\sum_{\ell\le z}1/\ell\ll V\)，给出三种累计上界。

这给出了可用于必要性计数的真端点上界。39ed 所需的联合卷积下界仍开放。结合已有的双余数必要条件，纸面上还能把每类 \(L_X^2/V_X\) 量级的必要计数移出 \(B=\lfloor L_X^2 V_X^{3-\varepsilon}\rfloor\) 的前缀，其中 \(L_X=\log X\)、\(V_X=1+\log\log X\)，\(0<\varepsilon<1\) 固定。因为 \(\log B\asymp V_X\)，有 \(Q(B)\ll L_X^2 V_X^{-1-\varepsilon}(1+\log V_X)^2=o(L_X^2/V_X)\)。[已形式化的双余数必要条件](Chen39RightResidueSupply.lean)

## 复验

从 `goldbach-two-sol-1130/lean` 运行，复用 `Chen39ThirdNecessary` 及其已编译依赖。Lean 4.36.0 严格整文件检查退出码为 0。`genuine_cofactor_row_upper` 和 `endpoint_capacities` 的公理依赖均为 `propext`、`Classical.choice`、`Quot.sound`。

```powershell
$env:LEAN_NUM_THREADS = '1'
$env:LEAN_PATH = 'tools\audit39public;' + $env:LEAN_PATH
lake env lean -DautoImplicit=false -DwarningAsError=true 'goldbach-chen-39ed\normal-sol\Chen39FourRootUpper.lean'
```
