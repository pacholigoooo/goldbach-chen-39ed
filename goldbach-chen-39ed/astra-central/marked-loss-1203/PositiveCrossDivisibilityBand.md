# 差级真标签的跨整除有匹配的真实误收下界

沿用[原五轮双短标签的真实母列](SignedTagCellTransfer.md)。\(q=ra,\ t=q+6=sb,\ p=n-q\)。原窗 \(X+\lfloor X/2\rfloor<n\le2X,\ n\equiv4\bmod6\)，\(q,t\) 均在原中央物理窗。真陈 \(p\)、真 \(U\)、\(V\in P_2,\ P^-(V)>X^{.1685}\)，两条原伴随 \(5U,V\) 皆为 \(P_2\)。六数全积平方自由。用逐格转移的固定 \(P^-(p+2)>X^\eta\)。记 \(L=\log X,\ Z_n=X\mathfrak S_6(n)/L^6\)。

有固定 \(0<\sigma\ll\lambda,\ \xi_0>3\lambda,\ \rho,\eta>0\)。对固定 \(A>0\)、充分大的 \(X\)，每个原目标除 \(O_A(X^{1-\rho})\) 个例外外，对所有二幂 \(8\le M\le L^A\) 有
\[
                         \gg_A Z_n/(M^2 X^\sigma L)                           \tag{1}
\]
个不同 \(q\) 同时满足
\[
 S<s\le2S,\quad S=X^\sigma,\qquad R<r\le R^{4/3},\quad R=X^\lambda,\qquad
 s\mid r+6,\quad a=b=1\bmod[24,M],\quad P^-(a),P^-(b)>X^{\xi_0}.
\]
两标是真素且各为本轴唯一短标，\(r\gg s^2,\ rs<\sqrt X\)。这些点前门过、反门不过。由 \(s=11\bmod24,\ r=-6\bmod s\)，实际交叉位 \((r/s)=(-6/s)=+1\)，两份余商交叉位也皆正。故 (1) 给原负交叉位已经退回之后仍存的一笔双合误收。取整库中心粗度 \(X^\sigma\)、同一真左和双伴随掩码，[前门同权上费 (2)](CrossDivisibilityOfPrimeTags.md) 为 \(O(Z_n/(M^2X^\sigma L))\)，与 (1) 匹配。原 \(.0045\) 强库另有上界，此处的小 \(s\) 不能带入那份下界。

## 标签母上的进程与稀度

置 \(D=[24,M]\)。固定 \(s=11\bmod24\) 后，原余商条件给 \(r=s-6\bmod D\)，另需 \(r=-6\bmod s\)。在模 \(Ds\) 的这一单位类上，
\[
 \sum_{\substack{S<s\le2S\\s=11\bmod24}}\frac{1}{s-4}
 \sum_{\substack{R<r\le R^{4/3}\\r=s-6\bmod D,\ r=-6\bmod s}}
                         \frac1{r-4}\asymp_A\frac1{M S L}.                 \tag{2}
\]
两层都只求真素。取 \(2\sigma<\lambda\)，在每个 \(r\) 倍增箱的素数尺度对 \(Ds\) 用普通 BV，外部 \(1/s\ll1/S\) 保住全部 \(S^{-1}\)，任意对数省支付 \(M\le L^A\)。分部求和并合计宽指数段给固定的 \(\log(4/3)\)，剩下 \(s\) 的主权为 \(1/(\varphi(D)s^2)\)，固定类素数定理给 (2)。每对允许标签贡献模 \([4200,M]rs\) 的一个 \(q\) 类，母列给另一份 \(\asymp1/M\)，故准确公共系数 \(\mathcal H\asymp_A1/(M^2SL)\)。

## 母列的相对误差

用原真 \(U\) 正母、整件 \(V\) 素积逆母及 \(\eta_V=.1685\) 的分段行。该行的高标、排序积分全在 \(V\)，不含两个外标。\(s,r<X^{\xi_0}\)，取两左根的低截止 \(X^\kappa<X^\sigma\)，则两标处的实际局部因子分别为 \(1/(s-4),1/(r-4)\)。正、负报价共乘同一真实标对和。两标签指数组合改得更远只改变 (2)，不改变已核的严格正净系数。[两母局部因子](ThinDoubleTagsTrueLeft.md#窄素段的主量) · [普通分段行的固定正余量](../../Chen39ExceptionalShiftedMotherBV.md#选左符号后再作同权右筛)

为支付 \(\mathcal H\) 中的幂次损失，先选 \(\lambda\) 使 \(rs\) 放进原半级及真左格余量。取 \(0<\theta_1<\lambda/3\)，同时小于 Gallagher 对母素因子所容的固定小指数。先以 \(s\le X^{\lambda/3}\) 预算。对最终本原导子 \(k>X^{\theta_1}\)，原 Vaughan 均值或素积两组乘性大筛及本原化端点给 \(O(X^{1-\Delta})\)，某固定 \(\Delta>0\) 可在选 \(\sigma\) 前确定。最后取 \(\sigma<\min(\Delta,\theta_1,\lambda/3)/10\)。标对限制 \(s\mid r+6\) 只减少完整模上的有界次除数权，大段仍小于 \(\mathcal H X/L^B\) 对每个固定 \(B\)。

若 \(k\le X^{\theta_1}\)，必有 \(r\nmid k\)。令 \(d\) 为原奇筛模，略去轮与多对数二部。若 \(s\nmid k\)，正交分母上的 \(1/((r-1)(s-1))\) 保留实际跨标和。每个本原字符的绝对系数至多 \(L^{C_A}\mathcal H\tau(k)^{C_A}/\varphi(k)\)。若 \(s\mid k\)，每个 \(k\) 至多含 \(O_{\sigma,\theta_1}(1)\) 枚本段 \(s\)。宽 \(r\) 段以 Brun–Titchmarsh 给 \(\sum_{r=-6(s)}1/r\ll1/s\)，还留有真实正交因子 \(1/(s-1)\)。筛模支持 \((d,rs)=1\)，故 \(s\) 在输出中只出现一次。除原固定阶除数、对数因子外，系数上价为
\[
      \sum_{\substack{s\mid k\\S<s\le2S}}\frac1{s^2\varphi(k/s)}
          \ll_{\sigma,\theta_1}\frac1{S\varphi(k)}
          \ll_A L^{C_A}\mathcal H/\varphi(k).                              \tag{3}
\]
对 \(L^{B_0}<k\le X^{\theta_1}\) 以该系数的 \(1/\varphi(k)\) 得到所需任意对数省，再用原 Gallagher 本原角色总和；对 \(1<k\le L^{B_0}\) 用 Siegel–Walfisz。非主角色的次数及除数权可在 \(B_0\) 中支付。素积母固定其余真实素因子后作相同估计。主角色给上面的共同系数。只取无扭粗左母，再按 (2a) 转移。普通绝对 \(X/L^B\) 误差本身不足以支付 \(\mathcal H X\)。[本原化与大、小导子原界](../../Chen39ExceptionalShiftedMotherBV.md#带平移二次特征的普通半级估计)

补全实际标对时，一枚 \(s\mid d\) 的倒数质量至多 \(O(S^{-2})\)；一枚 \(r\mid d\) 至多 \(O((RS)^{-1})\)，因为固定 \(r\) 时 \(s\mid r+6\) 在本箱只有 \(O_\sigma(1)\) 种。每个 \(d\) 吞下的真标数有界，相对于 (2) 仍有幂省。低筛在标格上照原作法删去相应素，余商平方另审。

## 平方尾和同一个真左

小标平方尾必须保留跨整除。对 \(s^2\mid t\) 每对收费 \(O(X/(r s^2)+1)\)。用 \(\sum_{r=-6(s)}1/r\ll1/s\) 合计，得 \(O(X/S^2+X^{O(\lambda)})\)。\(r^2\mid q\) 按整窗 \(O(X/R+\sqrt X)\)。每一枚不相容的小标 \(s\mid(n+6)(n+8)\) 只费 \(O(X/S^2+X^{O(\lambda)})\)，大标 \(r\mid n(n+2)\) 费 \(O(X/(RS)+X^{O(\lambda)})\)，每目标只有有界多枚。其余跨根公共素来自余商或真正粗的 \(V,U\)，大于 \(X^{\xi_0}\) 或各自固定粗限，并整除 \(n+O(1)\)。选 \(\sigma\) 小于这些固定指数，故都付得起。真左 \(p+2\) 的平方尾至多 \(O(\sqrt X)\)。

每条真实 \([4200,M]rs\) 进程冻结右谓词，使用[原粗左上盖及逐格真左 (2a)](SignedTagCellTransfer.md#在各自真实标签进程中转回真陈)。被选格容量之和 \(\asymp X\mathcal H\)，低于门槛的格合计至多损 \(O(X\mathcal H/L^B)\)，可取固定 \(B>8\)。其余格还原同一真陈左给 \(\gg Z_n\mathcal H\) 个真实点，各格共享原幂次例外。两个短标唯一，故 (1) 按不同 \(q\) 计。此下界中的 \(r\ll X\) 与 \(s\ll X\) 说明全数都是双合。要据跨门率逼出真 \(q\)，尚需在同一原目标取得超出这个匹配误收量的供给。
