# 困难类 B 的真四素数交集

计数集合 [primeOverlap](Chen39FastBPrimeOverlap.lean#L33) 使用共同的左端区间 \(N<b\le2N\)。其中 \(b,b+\Delta\) 都是素数，且 \(b+2=5v,\ b+\Delta+2=5w\)，\(v,w\) 都是素数。这两个余因子由 \(b,\Delta\) 唯一确定。

取截断 \(z=\lfloor N^{1/131072}\rfloor\)。充分大 \(N\) 时 \(5z\le N\)，所以 \(b,b+\Delta,v,w\) 都大于 \(z\)。每个 \(\ell\le z,\ \ell\ne5\) 的素数都避开 \(b,b+2,b+\Delta,b+\Delta+2\)。因此可以沿用已验证的四根区间筛，只把模 5 的禁根集合置空。若 \(30\mid\Delta\)，原本模 5 恰有两根 \(0,-2\)，故 \(z\ge5\) 时密度恰好多乘 \(5/3\)。

原模块的一致密度界只使用 \(0<\Delta\le3N\)、\(6\mid\Delta\)；其差积控制碰根的素数。区间筛的取整余项为 \(z^{2080}\)，可吸收到 \(N/\log^4 N\)。因此存在单一常数 \(C\) 和共同尺度门槛，对所有这样的正位移有
\[
  \le C N(1+\log(2+\log N))^2/\log^4 N .
\]
[原一致四根模块](../../../tools/Chen39UniformShiftOverlap.lean)

## 导入

模块为 `Chen39FastBPrimeOverlap`，同名命名空间公开以下声明。

| 声明 | 用法 |
| --- | --- |
| `density_skipFive_eq` | 省略模 5 后的精确局部乘数 |
| `eventually_card_primeOverlap_le_log_four` | 直接计数 \(N<b\le2N\) 的四真素数 |
| `eventually_card_inter_le_log_four` | 两行目标的交集。对 \(q<r\)，用 \(b=n-r\)，只在较小左端要求 \(N<b\le2N\) |

在 `goldbach-two-sol-1130\lean` 的 Lean 4.36.0 `lake env` 中把以下路径放到原 `LEAN_PATH` 前面，然后用 `import Chen39FastBPrimeOverlap`。

1. `goldbach-chen-39ed\fast-sol\b-prime-overlap\olean`
2. `tools\audit39public\evening1202\residue-olean`
3. `tools\audit39public\finitefamily`
4. `goldbach-chen-39ed\fast-sol\.build`
