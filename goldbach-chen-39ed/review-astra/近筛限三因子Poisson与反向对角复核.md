# 近筛限三因子的 Poisson 复核

2026 年 12 月 3 日。保留困难 B 行的 \(p=b_0+m_0i=5w-2\)、原物理窗与同一个 \(C=B_+-B_-\)。只取 \(X^{.360}<d=Ph\le X^{.370}\) 且 \(c_1y<P<c_2y,\ y\asymp X^{1/3}\) 的原平方自由除数。原稿的 \(0.9988\) 指三自由变量平滑后所有非零对偶频率之和的指数。在式 (1) 指定的 \(\alpha\) 上该数成立。第 59 行的原平滑给硬窗 \(0.9996\)，下文给出使原硬三因子窗也达到 \(0.9988\) 的修改。第 163 行把反向 \(h_1=h_2\) 的非对角留作临界项，可以直接用计数省一个 \(H\)。[Sol 原稿](../fast-sol/Chen39CriticalTypeIII.md#L13)

## 圆周频率和实际相位

在 \(\mathbb T\) 上可定义 \(\mathcal A\) 为存在一个实代表 \(\tilde\alpha\) 使 \(\tilde\alpha/m_0=A/q+\beta,\ (A,q)=1,\ q\) 平方自由，\(X^{.140}\le q\le X^{.165}\)，\(|\beta|\le X^{-.994}\)。等价的定义是到 \(m_0A/q\) 的圆周距离不超过 \(m_0X^{-.994}\)。也可以指定 \(\tilde\alpha\in[0,1)\)，此时选取的弧集可能较小。两种选法的逐点估计都成立。[原稿式 (1)](../fast-sol/Chen39CriticalTypeIII.md#L16)

实代表会改变原稿第 13 行按实数检验的结果。例如 \(m_0=1050,\ X=q^7\)，取不整除 \(m_0\) 的大素数 \(q\)。用 \(\tilde\alpha=m_0/q\) 时 \(q=X^{1/7}\) 合格。换成 \(\tilde\alpha+1\) 后，\((\tilde\alpha+1)/m_0=(q+m_0)/(m_0q)\) 已约分，分母含 \(25\)。任何其他平方自由 \(q_1\le X^{.165}\) 的有理数与它相距至少 \(1/(m_0q q_1)\gg X^{-.994}\)。圆周上的 \(\widehat F\) 对两个代表相等。

每个 \(d,s\) 写 \(D=m_0d\)，并令 \(c_d\) 同时代表 \(b_0\bmod m_0,-2\bmod d\)。\((s,D)>1\) 时没有解。其余情形记 \(q_D=(q,D),\ q_s=(q,s),\ q'=q/(q_Dq_s)\)。因 \(q\) 平方自由，这三者两两互素。置 \(u\equiv As\overline{q/q'}\pmod{q'}\)，\(C_D=e_{q_D}(A\overline{q/q_D}\,c_d)\)，模 1 的因子取 1。局部 \(q_s\) 给 1，\(q_D\) 给常数 \(C_D\)。在原 \(i\) 坐标还须保留 \(e(-\tilde\alpha b_0/m_0)\)。这些单位因子在逐行取模时消失，有符号重构时应写回。因 \(q<P,\ h\ll X^{.370-1/3},\ s\le X^{.0008}\)，有 \(q'\gg_W X^{.140-(.370-1/3)-.0008}\ge X^{.102}\)。[原物理窗与公共素因子](../fast-sol/Chen39CriticalTypeIII.md#L43)

令 \(\mathcal L=Dq'\)，\(\Phi(\mathbf x)\) 含三个平滑因子窗、平滑物理乘积窗、原对数权和 \(e(\beta s x_1x_2x_3)\)。取 \(\widehat\Phi(\boldsymbol\xi)=\int\Phi(\mathbf x)e(-\boldsymbol\xi\cdot\mathbf x)\,d\mathbf x\)。除了原来的 \(\mu(d)a_s\)，每行的精确 Poisson 式为
\[
 e(-\tilde\alpha b_0/m_0)C_D\,\mathcal L^{-3}
 \sum_{\mathbf k\in\mathbb Z^3}\widehat\Phi(\mathbf k/\mathcal L)
 \sum_{\substack{\mathbf x\bmod\mathcal L\\s x_1x_2x_3\equiv c_d\bmod D}}
 e_{q'}(u x_1x_2x_3)e_{\mathcal L}(\mathbf k\cdot\mathbf x).
\]
在 \(q'\) 处三个 \(x_i\) 都遍历全域。CRT 的其余缩放是单位，不改变各坐标是否为零。[原稿的局部完备和](../fast-sol/Chen39CriticalTypeIII.md#L69)

## 局部频率和全零项

下表的 \(j\) 是三个对偶坐标在 \(\mathbb F_\ell\) 中非零的个数。第一列完备和有约束 \(xyz=t\ne0\)。第二列有相位 \(e_\ell(uxyz)\)，其中 \(u\ne0\)。

| \(j\) | \(\ell\mid d\) | \(\ell\mid q'\) |
|---|---:|---:|
| 0 | \((\ell-1)^2\) | \(\ell(2\ell-1)\) |
| 1 | \(-(\ell-1)\) | \(\ell(\ell-1)\) |
| 2 | \(1\) | \(-\ell\) |
| 3 | 三重 Kloosterman 和，模至多 \(3\ell\) | 普通 Kloosterman 和乘 \(\ell\)，模至多 \(2\ell^{3/2}\) |

第二列先对 \(z\) 求和即得 \(\ell\sum_{xy=-k_3/u}e_\ell(k_1x+k_2y)\)。只要有非零坐标即可重排使 \(k_3\ne0\)。第一列全非零时分别换元 \(x_i\mapsto k_i x_i\)，乘积变为非零的 \(t k_1 k_2 k_3\)。固定 \(m_0\) 层只费常数。[Deligne 的原证明](https://www.numdam.org/item/PMIHES_1974__43__273_0/) · [归一和的定义与界，命题 3.1](https://people.math.ethz.ch/~kowalski/moment-theory.pdf#page=54)

独立用素模 \(2,3,5,7,11\) 复算每列各 3,660 组完整频率，按根单位的整数系数比较。另取 \(D=20,\ q=42,\ s=c_d=3,\ A=1\)，在 \(3xyz=3\bmod20\) 的 21,952 个模 140 三元组上逐个验证 \(e_{42}(3xyz)=-e_7(4xyz)\)。此小例同时用到 \(q_D,q_s,q'\) 三层。

全零向量在 \(D\) 层恰给 \(\varphi(D)^2\)，在 \(q'\) 层给 \(\prod_{\ell\mid q'}\ell(2\ell-1)\)。故每行连同 \(\mathcal L^{-3}\) 及积分后至多 \(X^{1+o(1)}/(s d q')\)。对 \(s,d\) 求和只费 \(X^{o(1)}\) 的倒数和，得到 \(O(X^{.898+o(1)})\)。[原稿的零频估计](../fast-sol/Chen39CriticalTypeIII.md#L114)

## 非本原向量、Parseval 和硬端点

令 \(N_i\) 为三因子箱长度，\(K_i=\lceil\mathcal L X^{.007}/N_i\rceil\)。三个大因子均在 \(X^{1/3-.0002}\) 与 \(O(X^{1/3+.0001})\) 之间。于是 \(\max K_i\ll X^{.208867}<P\)，\(\min K_i/(hq')\gg_W X^{.0069}\)。非零整数向量不会在 \(P\) 处三个坐标全零。一旦剥去 \(P\) 的这一层，计数可以把零坐标包含在内。[对偶箱](../fast-sol/Chen39CriticalTypeIII.md#L81)


平滑支撑在各坐标均短于 \(\mathcal L\)，周期化无重叠，故 \(\sum_{\mathbf k}|\widehat\Phi(\mathbf k/\mathcal L)|^2=\mathcal L^3\int|\Phi|^2\)。代入 \(\prod_i K_i\ll\mathcal L^3X^{.021}/(N_1N_2N_3)\)，每个 \(d,s\) 的非零项至多 \(d(q')^{3/2}X^{.0105+o(1)}\)。\(\sum_{d\le X^{.370}}d\ll X^{.740}\)，\(\sum_{s\le X^{.0008}}|a_s|\ll X^{.0008+o(1)}\)。总指数为 \(.740+.2475+.0105+.0008=.9988\)。[Poisson 归一和式 (5)](../fast-sol/Chen39CriticalTypeIII.md#L99)

原稿相对端宽 \(X^{-.0004}\) 产生 \(X^{.9996+o(1)}\) 的费用。可改取 \(X^{-.0013}\)。单位箱中光滑截断每阶求导至多费 \(X^{.0013}\)，物理相位每阶至多费 \(X^{.006}\)，因为 \(|\beta|sN_1N_2N_3\ll X^{.006}\)。Leibniz 公式按总阶 \(r\) 分配导数，合计 \(O_r(X^{.006r+o(1)})\)，仍低于 \(X^{.007r}\)。混合分部积分可使对偶箱外的绝对尾项省任意固定幂。物理前缀两端以宏观尺度 \(X\) 设端宽，受影响物理整数至多 \(O(X^{.9987}+1)\)，每点的因子与除数重数合计为 \(X^{o(1)}\)。单因子端片以 \(N_i\) 设端宽，先数其他因子再用同一标签重数，也至多 \(X^{.9987+o(1)}\)。这使硬窗三因子部分在 \(\mathcal A\) 上仍为 \(O(X^{.9988+o(1)})\)，对共同物理前缀一致。[原硬端片与导数预算](../fast-sol/Chen39CriticalTypeIII.md#L59)

## 原投影的范围

四阶 Heath–Brown 展开中，若没有达到 \(2/3-.0001\) 的单因子，也没有落在 \([1/3+.0001,2/3-.0001]\) 的子集和，则恰有三个指数大于 \(1/3-.0002\)。若只有两个，从其中一个开始加入除另一个外的小因子，首次越过下端时至多达到上端，引出矛盾。三枚大因子均超过截短 Möbius 的 \(1/4\)，权只有 \(1\) 或 \(\log\)。I 型步相位为 \(\alpha dm\)。II 型在 \(m=\log_X M\le1-.370-\nu\) 取 \(u_0=d\)，其余取 \(u_0=P\)。后一种 \(u_0\) 在 \(m\le2/3-.0001+o(1)\) 有固定裕量，且 \(d^2/P\ll X^{.406667}\)。长变量可按是否至少 \(\sqrt{x}\) 分向，共同物理前缀按原稿的乘积截窗保留。[原稿的箱分类](../fast-sol/Chen39CriticalTypeIII.md#L34) · [Shao–Teräväinen 命题 6.6](https://arxiv.org/pdf/2006.05954#page=29)

整份 \(F\) 在 \(\mathcal A\) 上可沿用 \(\sigma=\min(.0002,.001/A_*)\)，其中 \(A_*\) 来自 II 型的等分布定理。Bessel 在实际 \(C\) 和单射 \(k(n)\) 上给式 (6)，相对 \(|E|X/\log^4 X\) 的幂省需要 \(\eta_E<2\sigma\)。这个数值选择不能给 \(\eta_E=.0005\)。例如 \(X=r^5,\ \alpha=m_0/r\)，其中 \(r\nmid m_0\) 为大素数，则 \(\alpha\) 属原小弧；它的每个提升在除以 \(m_0\) 后仍有分母因子 \(r=X^{.2}\)，到式 (1) 任一有理数的距离至少 \(1/(m_0rX^{.165})\)。本稿的三因子估计没有覆盖这点。若另用项目 GRH，原主弧对这一标记子族有完整的剩余 \(h\) 截点差，较小端点 \(\gg X^{.360-1/3-.02}=X^{1/150}\)。[投影与剩余量](../fast-sol/Chen39CriticalTypeIII.md#L118)

## 反向 Cauchy 中可删去的同标签非对角

第 163 行按 \(m_2,j\) 先固定，把长度小于一格的 \(n\) 行都算作可能有一个点，从而高估了 \(h_1=h_2\) 的费用。令 \(M\asymp X^{2/3},\ N\asymp R\asymp X^{1/3},\ P\asymp R,\ h\asymp H\)。先固定 \(P,h,n\)。若 \(n\) 不是模 \(m_0Ph\) 的单位则无项；其余情况下 \(m_1,m_2\) 各自只占模 \(m_0Ph\) 的一个长进程。对原除数有界的系数，连同 \(m_1=m_2\) 全数进去，绝对量也至多
\[
 X^{o(1)}\sum_{P,h,n}\left(1+\frac M{Ph}\right)^2
 \ll X^{o(1)}\frac{NM^2}{RH}.
\]
乘反向外因子 \(NR\)，得 \(O(X^{2+o(1)}/H)\)。原 \(Ph>X^{.360}\) 给 \(H\gg X^{2/75}\)。更一般地，限制 \((h_1,h_2)\ge K\) 时，\(\sum 1/(h_1h_2)\ll\sum_{g\ge K}g^{-2}\ll1/K\)，同法得到 \(X^{2+o(1)}/K\)。小公因子的不同标签仍需另估。[需要收窄的原说法](../fast-sol/Chen39CriticalTypeIII.md#L163) · [Matomäki 的平方展开](https://users.utu.fi/ksmato/wp-content/uploads/sites/1432/2025/04/B-Vexpsum.pdf#page=7)

正向式 (8) 在原稿选的单位短系数下仍有正对角下界。式 (9) 右侧的 \(h\) 应沿用式 (8) 的 \((h,m_0)=1\)，因为只有这些标签才有相应的中心化乘积系数。取足够大的素数 \(h\in[H,2H)\) 已足以保住其下界。上述修改只删去反向平方展开中确有幂省的一部分。[正向对角的标签范围](../fast-sol/Chen39CriticalTypeIII.md#L145)
