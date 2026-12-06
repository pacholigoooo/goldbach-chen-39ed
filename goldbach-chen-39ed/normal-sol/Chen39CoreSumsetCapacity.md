# 39ed 模 30 为 16 的共同核心和加法容量

设原窗目标上端的最后一个 $16\bmod30$ 整数为

$$
 N_X=16+30\left\lfloor\frac{2X-16}{30}\right\rfloor,\qquad
 U_X=\left\lfloor\frac{N_X-21}{5}\right\rfloor .
$$

令 $C_X$ 为 $u\le U_X$、$u\equiv5\pmod6$ 且 $u,5u-2$ 都是素数的集合。由于核心都在同一模六类，这个集合精确等于直接截到 $\lfloor(2X-21)/5\rfloor$ 的核心集合。窗口内非小端见证的右端只有两种。

| 右端 | 实际左端 | 共同核心上端 |
| --- | --- | --- |
| $q_A=5u-8\equiv17\pmod{30}$ | $p\equiv29\pmod{30}$，所以 $p\ge29$ | $5u=n-p+8\le N_X-21$ |
| $q_B=5u-2\equiv23\pmod{30}$ | $p=5v-2\equiv23\pmod{30}$，且 $v\in C_X$ | $5u,5v\le N_X-21$ |

$X=23,n=46,u=5$ 时两支都可以使用同一个 $u$。两组 $(p,q)$ 分别为 $(29,17)$、$(23,23)$，且 $u=U_X$。若额外要求六式全积平方自由，第二支因 $5\mid p+2$ 且 $5\mid q+2$ 而被删去。此处按冻结题允许的原见证计数。[原窗与双重见证的严格 Lean](Chen39CoreSumsetCapacity.lean)

## 目标并集和第二支的无序容量

令 $B_X\subset C_X$ 是额外满足 $5u+4$ 真素、$\Omega(5u+6)\le2$ 的右核心。第二支目标恰为

$$
 \mathcal T_B=\mathcal T_X\cap\{5(u+v)-4:u\in B_X,\ v\in C_X\},
$$

其中 $\mathcal T_X$ 为原窗口中 $16\bmod30$ 的目标。将 $(u,v)$ 去顺序之后，大小为 $b(C-b)+\binom{b+1}{2}$ 的标签集能覆盖 $\mathcal T_B$，其中 $b=\lvert B_X\rvert,C=\lvert C_X\rvert$。第一项是一个元素在 $B_X$ 之外的配对，第二项包含 $B_X$ 内的对角。不同无序对可能给出同一个目标，且还要通过实际原窗。若 $n\in\mathcal T_B$，两枚核心至少一枚满足 $10u\ge n+4$。[精确原窗像集与无序容量](Chen39CoreSumsetCapacity.lean)

小端目标可以用右端 5 表示。左端 5 时交换两端即可。左端 3 且 $n\equiv16\pmod{30}$ 时，$q+2$ 同时被 3 和 5 整除，$P_2$ 迫使 $q+2=15$，因此仅有 $n=16$，而该目标也可用右端 5。用 $L_X=\#\{p\le2X:p\text{ 真陈}\}$ 记左容量，小端目标至多 $L_X=o(X)$。在冻结假设下，设 $E_X=O(X^{1-\delta})$ 为允许的例外，则

$$
 \lvert\mathcal T_A\rvert\ \ge\ \lvert\mathcal T_X\rvert-E_X-L_X-b(C-b)-\binom{b+1}{2}.
$$

$\lvert\mathcal T_X\rvert=X/60+O(1)$。若 $C=o(\sqrt X)$，第一支在这一行覆盖的相对比例趋于 1。若第二支覆盖正的线性比例，则 $C\gg\sqrt X$。用较宽松的小端容量，Lean 严格给出充分大 $X$ 上的分岔 $\lvert\mathcal T_A\rvert\ge X/960$ 或 $C+1\ge\sqrt{X/480}$。[小端归并](Chen39SixteenSmallEndpoints.lean) · [原冻结前提的分岔](Chen39CoreSumsetCapacity.lean)

此前对每个固定相容目标等差类已有去重后实际右核心的严格下界 $\gg\log^2X/(1+\log\log X)$。对两支分别加权再去重会保留第一支的 $1+\log\log X$ 左容量代价。第二支承担正比例时，新的分岔提高了这个量级。[相容等差类上的已编下界](../fast-sol/Chen39SharedCoreNecessity.lean)

## 只需总关联数的近线性条件

令 $M(X)$ 为任意一份实际正规见证关联数，右端只来自大小为 $S(X)$ 的活跃核心集合。每个 $u$ 有两个可能的右端，每个右端的目标数至多 $L_X$，所以 $M(X)\le2S(X)L_X$。可以按不同 $(n,q)$ 计，也可以合并同一个 $(n,u)$ 的两个见证。若给出 $M(X)\gg X^2/\log^aX$，则现有严格左陈上界推出

$$
 S(X)\gg \frac{X}{\log^{a-2}X\,(1+\log\log X)}.
$$

这只要求一个总关联数下界。若从包括小端的原见证计数出发，每个目标至多三条小端见证，删去 $O(X)$ 条后仍有同一平均下界。冻结命题本身给出约 $X/60$ 个不同目标，这一级别的关联数需要进一步输入。[泛型平均消费的严格 Lean](Chen39CoreSumsetCapacity.lean) · [已编左陈容量](../../tools/Chen39ThirdNecessary.lean#L130)

若强平均发生在第二支本身，保留每个 $(n,q_B)$ 的不同见证。它由有序核心 $(u,v)\in B_X\times C_X$ 决定，故 $M_B\le bC\le C^2$。从 $M_B\gg X^2/\log^aX$ 得 $C\gg X/\log^{a/2}X$。第二支的左端还必须属于 $p,(p+2)/5$ 同时为素的库存。该库存的现有上界是 $O(X/\log^2X)$，所以同时有实际右核心下界 $b\gg X/\log^{a-2}X$。例如 $a=6$ 时，分别得到共同核心 $X/\log^3X$ 和活跃第二支右核心 $X/\log^4X$ 的下界。[第二支左素对的已编上界](../../tools/Chen39WeightedLift.lean#L128)
