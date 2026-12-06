# 39ed 奇合数的最大素因子扣项

在同一选中轮模和原目标上，令 \(t=q+6\)、\(v=\log P^+(t)/\log X\)。从 P11 真右候选删掉下表五带，总代价最终至多 \(0.00070\mathcal M\)。若再删 \(\Omega(t)=11,\ v>0.85\)，合计最终至多 \(0.00073\mathcal M\)。\(\Omega\) 计重数，两个扣项仍取同一个 \(q\)。[整数证书](chen39_odd_max_bands.py)

| \(k=\Omega(t)\) | 删除 \(v\le\beta_k\) | 母量上界，归一到 \((U-L)/\log X\) |
| --- | ---: | ---: |
| 3 | \(0.338\) | \(0.00114\) |
| 5 | \(0.224\) | \(0.00084\) |
| 7 | \(0.184\) | \(0.00097\) |
| 9 | \(0.164\) | \(0.00097\) |
| 11 | \(0.159\) | \(0.00144\) |
| 11 | 另可删 \(v>0.85\) | \(0.00024\) |

## 物理窗内按最大素因子分解

设 \(L=\lfloor5X/6\rfloor\)、\(U=\lfloor7X/8\rfloor\)、\(J=(L,U]\)，\(\lambda=1/200\)。库存的乘积窗是 \((L+6,U+6]\)，最终完全位于 \((0,X)\)。对每个 \(t\) 选其最大素因子 \(r\)，剩余 \(k-1\) 个素因子按弱升序排列，积为 \(P\)。即使最大因子重复，\(r\) 及商 \(P=t/r\) 也唯一，每个 \(t\) 仍计一次。固定前缀后，末素满足 \(r\ge p_{k-1}\) 并处在平移窗除以 \(P\) 的区间。若还有 \(X^\alpha<r\le X^\beta\)，精确上下界分别为
\[
 v_P=\max\!\left(p_{k-1}-1,\lfloor X^\alpha\rfloor,\left\lfloor\frac{L+6}{P}\right\rfloor\right),
 \qquad w_P=\min\!\left(\lfloor X^\beta\rfloor,\left\lfloor\frac{U+6}{P}\right\rfloor\right).
\]
内层个数为 \((\pi(w_P)-\pi(v_P))_+\)。五个低端带的实际有限库存只要求 \(r\le X^{\beta_k}\)，去掉 \(v_P\) 中的 \(\lfloor X^\alpha\rfloor\)。[精确有限切片](Chen39CaiLastFactor.lean#L104)

若切片有质量，则 \(X/P\ge r\ge X^\lambda\)。普通 PNT 在此范围对前缀统一，整个末素物理窗的计数为 \((1+o(1))(U-L)/[P\log(X/P)]\)。边界外的固定对数箱保留同一个末素窗，投影边缘由前缀各坐标的素倒数极限支付。于是归一母量是在 \(u_i=\log p_i/\log X\) 的极限面 \(u_1+\cdots+u_k=1\) 上的排序积分，密度为 \(\prod_{i=1}^k u_i^{-1}\)。有限物理窗的 \(\log t/\log X=1+O(1/\log X)\)。特别地，五个低端带的筛选无需有限点满足 \(v\ge1/k\)，\(1/k\) 仅是极限面上最大坐标的下界。有限窗落在这条边界另一侧的点由投影薄边吸收。固定幂处若恰有素数，乘积里含此素的库存为 \(O_k(X^{1-\lambda})\)。[原窗统一 PNT](Chen39CaiLastFactor.lean#L219) · [投影和边界处理](Chen39CaiTrueStockAudit.md#L26)

在极限积分令 \(S=\sum_{i<k}u_i\)，末坐标为 \(1-S\)。保持末素是最大因子，前 \(k-1\) 个坐标的重排对称，因此可以对无序约束区域取积分再除以 \((k-1)!\)。重复坐标只在零体积边界。若在有限库存直接使用这个除数，先删平方再加回 \(O_k(X^{1-\lambda})\)，或者仍按弱升序计数并只在积分中除。放宽 \(u_i\le1-S\) 为 \(u_i\le\beta\)，得到可复算的母量上界
\[
 \widetilde I_k(\alpha,\beta)=\frac{1}{(k-1)!}
 \int_{\substack{\lambda\le u_i\le\beta\ (i<k)\\1-\beta\le S\le 1-\alpha}}
     \frac1{1-S}\prod_{i<k}\frac{du_i}{u_i} .
\]
五个低端带取 \(\alpha=1/k\)。高端带取 \((\alpha,\beta)=(0.85,1)\)，此时 \(u_i\le S\le0.15<1-S\)，最大因子条件自动满足。

## 同一六根与 Selberg 上筛

对真实右陈候选的上界保留 \(q\) 真素、\(q+2\) 的 \(X^{1/13}\)-粗性、原轮模和六式低遮罩。可放宽 \(q+2\) 的因子数上限及左陈条件，这样也覆盖已经通过真左陈转移的子集。\(t=q+6\) 坐标的六根为 \(0,4,6,-2,n+6,n+8\)。在 \(\ell>7\) 的单位类中删去母变量零根，得到原 \(V_0(n,Z)\)。上段取 \(h=1/4-10^{-13}\)，给 \(q\) 筛到 \(X^h\)，给 \(q+2\) 筛到 \(X^a\)，\(a=1/13\)。两个高根 \(6,4\) 互异且非零。所有库存行保留 1050 及物理积端点，排序、最大素因子幂界均是原加权 HBL 箱论证允许的仿射条件。支撑仍为低除数乘 Selberg 平方，整体具有固定的 (1/2) 以下幂差。[真实库存的加权 BV](Chen39CaiTrueStockAudit.md#L5) · [HBL 命题 2](https://arxiv.org/pdf/1504.00533#page=9)

与已用共同尺度
\[
 \mathcal M=\frac{U-L}{\varphi(1050)\log X}V_0(n,Z)
   \frac{4e^{2\gamma}\log^2 Z}{\log D_1\log D_2}
\]
相比，单位母量的 Selberg 上界系数为
\[
 C_a=\frac{d_1d_2}{4ha\mathcal D(h/a)},\qquad
 \mathcal D(s)=\int_0^s\rho(w)(1-w/s)\,dw,
 \qquad d_1=0.475-10^{-12},\quad d_2=0.025.
\]
取 \([0,2]\) 子积分并用 \(\rho(w)=1-\log w\) 于 \([1,2]\)，得到
\[
 \mathcal D(s)\ge 3-2\log 2-\frac{11/4-2\log 2}{s}.
\]
有理数证书给 \(C_a<0.129281045\)，甚至上包络乘 \(1.001\) 后仍小于 \(0.13\)。这留出 Farey–Brun 低上权损失及统一渐近误差。故每带真候选上界为 \((0.13\widetilde I_k+o(1))\mathcal M\)，对目标和选中轮模一致。五个低端带的母量和至多 \(0.00536\)，连高端带至多 \(0.00560\)。乘 \(0.13\) 后严格低于文首两条最终上界。[共同尺度及低权](Chen39P11QuotientOmega.md#L92) · [切换主项换算](Chen39CaiTrueStockAudit.md#L73)

## 可重跑的数值证书与余量

`chen39_odd_max_bands.py` 使用网格分母 \(G=1000\)。包含前缀坐标的格 \([i/G,(i+1)/G)\) 的倒数质量由凸性上界 \((1/i+1/(i+1))/2\)。按总格号 \(s_0\) 做整数卷积，保留 \((s_0+k-1)/G\ge1-\beta\) 且 \(s_0/G\le1-\alpha\) 的格。该格对末坐标倒数的上界是 \([\max(\alpha,1-(s_0+k-1)/G)]^{-1}\)。格的质量缩放后向上取整，所有循环和最终比较只用整数或有理数。脚本用 `python -B chen39_odd_max_bands.py` 可重跑，Windows 上也可通过本机实际的 Python 解释器绝对路径运行。[精确格网证书](chen39_odd_max_bands.py)

从已核的带符号四倍系数取 \(0.0104\) 余量，原候选数至少 \(0.0026\mathcal M\)。若另付 \(\mathcal M/1024\) 的归一商 P127 删除和独立 \(0.0006\mathcal M\) 扣项，再付本文五低一高带，也有
\[
 0.0026-1/1024-0.0006-0.00073>1/4000.
\]
这些最大素因子条件只依赖 \(q,X\)。可将它们并入选中轮模的固定右集合，再用同一个左陈转移。[带符号四倍端](Chen39CaiPhysicalPointwise.lean#L132) · [P127 的实际扣除](Chen39P11QuotientOmega.md#L214) · [相对供应转移](Chen39TrueChenShiftTransfer.lean#L115)

若整个 \(k=11\) 股都交给当前未分选 HBL Selberg 比较式，Cai 递推给未筛原窗母量 \(c_{11}(200)>0.57\)。又由 \(0\le\rho\le1\) 有 \(\mathcal D(s)\le s/2\)，所以该比较式中的 \(C_a>d_1d_2/(2\cdot(1/4)^2)>0.094\)（用实际 \(h<1/4\)）。预算项超过 \(0.0535\mathcal M\)，超出已建立的正余量。这个计算界定了整股比较式的适用范围，真筛后 \(k=11\) 的基数仍只有这里给出的分带上界。[Cai 递推](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=16) · [递推下界复算](chen39_odd_max_bands.py#L63)
