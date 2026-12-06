# 将真素左掩码的二次 Möbius 和换到实际粗糙合数

困难 B 行取原窗 \(X+\lfloor X/2\rfloor<n\le2X,\ n\equiv16\bmod30\) 及任一原相容固定轮 \(210\mid W\)。写 \(w=b+Wi,\ u=a+Wj,\ p=5w-2,\ v=5u-2,\ p+v=n,\ i+j=k(n)\)。两个原窗都是比例窗，\(p\le X\)。在 \(B_{+,t}\) 中 \(v=r_1r_2r_3\)，全部真素且 \(Y<r_1<r_2<r_3\le D_R\)，权为 \(\log u\log v\)。在 \(B_{-,t}\) 中 \(v=qP\)，两因子均真素且 \(Y<q\le D_R/Y,\ P>D_R\)，权为 \(\log u\log q\)。两臂均要求真素 \(u,v+6\)，还要求 \(v+8\) 真素（记 \(t=1\)）或恰为真素 \(t s\)、\(t\le s\)，包含平方。这里 \(L=\log X,\ J=1+\log L,\ Z=L^{40},\ Y=\exp(L/J^4),\ D_R=\lfloor\sqrt X/L^5\rfloor\)。所有结论均使用同一原整数 \(n,t,w,v\)。[原窗和实际右权](../../Chen39CompanionFibers.md)

## 原整数上的结论

令 \(G(w)=(\mu*\log^2)(w)/\log^2w,\ H_t=B_{+,t}+B_{-,t}\)。左窗内对一条件 \(\mathcal A\) 记
\[
 {\cal M}_{\mathcal A,t}(n)=
       \sum_{i+j=k(n)}{\bf1}_{\mathcal A(p)}\,H_t(j)G(w)\mu(wv).
 \tag{1}
\]
写 \(S_z(p)={\bf1}_{P^-(p)\ge z}\)，\(\mathrm{comp}_z=\{p\text{ 为合数},\ P^-(p)\ge z\}\)。在 **Dirichlet GRH** 下，对任何 \(M\asymp X^{1-\eta}\) 个相容原目标组成的 \(E\)，可取固定 \(0<\eta,\kappa\le10^{-4}\)，有
\[
 \sum_{n\in E}\sum_{Z<t\le X^\kappa}
       |{\cal M}_{\mathrm{prime},t}(n)+{\cal M}_{\mathrm{comp}_Y,t}(n)|
                  =o_W(MX/L^4).                                      \tag{2}
\]
该式也适用于分别测试两臂。若每个 \(n\) 先对 \(t\) 求和再取绝对值，(2) 覆盖**全部**真实标签，含 \(t=1\) 与 \(t\asymp\sqrt X\)。因 \(p\asymp X\)，每个真素 \(p\) 都通过这里的粗筛，(2) 左侧相加的两项在整数上不交。

另固定 \(\theta=2/25,\ s>2,\ a=\theta/s\)。在相同的量词下有
\[
\begin{split}
 \sum_{n\in E}\sum_{Z<t\le X^\kappa}
 |{\cal M}_{\mathrm{prime},t}(n)+{\cal M}_{\mathrm{comp}_{X^a},t}(n)|
 &\le \left(\frac{2\rho(s-1)}{\theta}+o(1)\right)
       \sum_{n\in E,t,\,\pm}\mathcal Z_{B_{\pm,t}}(n)
         +o(MX/L^4).                                               \tag{3}
\end{split}
\]
此处 \(\rho\) 为 Dickman 函数。逐臂也成立，右侧只取本臂的原双根库存。对两侧使用同一组依 \(n,t\) 选择的标签时，主项也只付实际选中的那些库。先合并标签的版本可用全部真实 \(t\)。由 (2)、(3) 相减，**实际合数** \(Y\le P^-(p)<X^a\) 在同一右臂上的二次 Möbius 和也服从 (3) 的绝对上盖。这里每个合数只出现一次。

| \(s\) | \(a\) | \(p\le X\) 的粗合数最多有几枚素因子，计重 | \(2\rho(s-1)/\theta\) 的严格上界 |
|---:|---:|---:|---:|
| \(25/4\) | \(8/625\) | 78 | .00440364 |
| \(13/2\) | \(4/325\) | 81 | .00215133 |
| \(7\) | \(2/175\) | 87 | .00049147 |
| \(8\) | \(1/100\) | 100 | .00002188 |

此前用 \(\theta=.04,\ a=1/175,\ s=7\) 得到的 .00098294 同样成立。下文对真实宽度 \(Q/(qX)\) 求和，使普通筛水平可加到 .08。所有小数由同一有理程序向外包围。[有理常数和有限核验](CheckRoughPrimeMobius.py)

**用回真素左端。** 记 \(V_{\pm,t}=\sum_{i+j=k(n),\,p\in\mathbb P} B_{\pm,t}(j)G(w)\mu^2(wv)\)，\(V_\Sigma=V_++V_-\)。在原伴随谱和同一任意选集上，项目已有 \(V_{\pm,t}\ge .13087250\,\mathcal Z_{B_{\pm,t}}-e_{\pm,t}\)，总误差 \(o(MX/L^4)\)。若需要同时用这份库存，取本稿指数与该谱所准许指数中较小者。于是以下是原来真素 \(p\) 上二次矩的单侧充分输入，仍待证明。

* 取 \(a=4/325\)。若所选集上 \(V_+\ge1.1V_-\)，且真实合数项 \({\cal M}_{\mathrm{comp}_{X^a}}(E)\le .02 V_\Sigma(E)\)，则该集上的有号真左素数权 \(\Delta(E)\ge .00558 V_\Sigma(E)-o(MX/L^4)\)。
* 取 \(a=2/175\)。相同库存比下，合数项的上侧可放至 \(.03 V_\Sigma(E)\)，得到 \(\Delta(E)\ge .00693 V_\Sigma(E)-o(MX/L^4)\)。

事实上两行真实粗筛误差占 \(V_\Sigma\) 的比例分别小于 .01644 和 .003756。由队长的恒等式 \(2\Delta={\cal M}_{\mathrm{prime}}+V_+-V_-\) 及 \(V_+-V_-\ge V_\Sigma/21\) 即得。这里仅粗糙合数项的**上侧**有待估计，每处仍检查同一个 \(w,v,t\) 的真因子。要恢复整窗的正比例还需要 \(V_\Sigma(E)\gg\Xi(E)\)，并按原伴随尾付 \(o(\Xi(E))\)。另一份独立的 .14655 库存系数可以进一步减费，表中两行只用本组已复算的 .13087250。[二次恒等式及共因子](../../Chen39QuadraticMobius.md) · [带下端的同点库存](PhysicalMobiusFibers.md) · [完整伴随尾与原右单位](../../Chen39CompanionFibers.md)

## 有号母列和浅层筛的全部频率

记 \(g(w)=\mu(w)G(w)\)。在真素 \(w\) 上 \(g=-1\)，在真素 \(r<s,\ w=rs\) 上 \(g=2\log r\log s/\log^2 w\)，其余点为零。研究原左窗上 \(g(w)\sum_{d\mid p}\lambda_d\)。所用 \(d\) 平方自由且与 \(5W\) 互素，\(|\lambda_d|\le1,\ d\le X^{.08+o(1)}\)。主弧取所有 \((h,q)=1,\ q\le Q=X^{.41},\ |\alpha-h/q|\le Q/(qX)\)。这些弧在充分大 \(X\) 时不交。

**小弧。** 打开 \(w=b\bmod W,\ 5w=2\bmod d\) 后，每个 \(d\) 只贡献绝对系数和为 1 的频移，频率写成 \(\beta=\alpha/W+h'/(Wd)\)。取 \(m\le X^{.164}\)，长素端的尺度 \(N\asymp_W X/m\)。Dirichlet 给 \(|q_0m\beta-A|\ll_W X^{.164}/N,\ q_0\le NX^{-.164}\)，并可取既约。若 \(q_0\le X^{.164}\)，清除 \(Wd\) 给 \(\alpha\) 的分母至多 \(O_W(dmq_0)\le X^{.408+o(1)}\)，相应分子误差至多 \(O_W(dX^{.164}/N)\le X^{-1+.408+o(1)}\)，已入一条主弧。于是小弧上
\[
             X^{.164}<q_0\le NX^{-.164}.
\]
对素数 \(w\) 用 \(m=1\)。对较小素因子 \(m\le X^{.164}\) 的 \(w=m s\)，固定 \(m\) 后，Vaughan 的素数指数和界
\((Nq_0^{-1/2}+N^{4/5}+(Nq_0)^{1/2})L^{O(1)}\)
给 \(O_W(NX^{-.082+o(1)})\)，\(\sum_m1/m\ll J\)。素幂差在这里也有裕量。若两枚素因子都至少为 \(X^{.164}\)，取 \(m=1\) 的同一逼近，二分长宽 \(R,S\) 的双线性和由 Cauchy 和几何和得
\[
   \ll_W X^{1+o(1)}(1/R+1/S+1/q_0+q_0/X)^{1/2}
      \ll_W X^{1-.082+o(1)} .
\]
具体地，平方后沿一侧的差 \(h\) 只须估 \(\sum_{h\le S}\min(R,\|h\beta\|^{-1})\ll (S/q_0+1)(R+q_0\log(2q_0))\)。乘积端点可在相邻半整数取截断 Perron，高度 \(X^3\) 的分离因子模为 1，只费对数。两因子的对称排序可改为有序卷积再扣平方。对每个物理前缀作部分求和恢复 \(\log^{-2}w\)。最后对 \(d\) 粗付 \(X^{.08+o(1)}\)，得到实际展开左列在全部小弧为 \(O(X^{.9985})\)。这一部分无须 GRH。[Vaughan，The Hardy–Littlewood Method，第 3 章](https://doi.org/10.1017/CBO9780511470929)

**主弧的真实进程。** 对每个 \(d\) 及 \(i\bmod q\) 先取实际 CRT 类，物理模至多 \(W[d,q]\)。在既约类内用队长的裸公式，\(\mu(w)\Lambda_2(w)\) 的密度为 \(2c_m/\varphi(m)\)。若其类与模的最大公因子为真素 \(\ell\)，只余 \(w=\ell s\)，以 GRH 素数进程公式处理 \(s\)。若含平方，则 \(\mu(w)=0\)。若含两枚不同素且两者乘积等于 \(w\)，则 \(w\le m\ll X^{.49+o(1)}\)，在原窗外。原每类前缀余项 \(O_\epsilon(X^{1/2+\epsilon})\) 一致，恢复 \(\log^{-2}w\) 及 \(e((\alpha-h/q)i)\) 时多付 \(O(1+Q/q)\)。至多 \(q\) 个类，故每频总余项
\[
  \ll_\epsilon X^{1/2+\epsilon}\,X^{.08+o(1)}q(1+Q/q)
                  \ll X^{.99+2\epsilon}.
 \tag{4}
\]
此处 \(q\) 与主弧宽度共用同一个 \(Q\)。归一物理核为 \(V(\beta)=\int_{i\ {\rm 左窗}} e(\beta i)\,di/\log^2(b+Wi)\)，\(\int_{|\beta|\le Q/X}|V(\beta)|\,d\beta\ll_W1/L\)。[原裸进程及非单位类公式](../../Chen39QuadraticMobius.md)

## 单个平方分母的主项

下表写出相对于固定轮的主弧系数。先略去公共的 \(2W/\varphi(W)\)。对 \(\ell\nmid W\)，记 \(\nu_\ell\) 为条件 \(w\) 是 \(\ell\)-进单位的均匀分布，\(\nu_\ell^{(1)}\) 为恰 \(\ell\parallel w\) 时的均匀分布。给定筛除数 \(d\)，将 \(\ell\mid d\) 时的事件 \(5w=2\bmod\ell\) 同时乘到两个分布中。写 \(u_\ell\) 为 \(\nu_\ell\) 的局部 Fourier 系数，\(v_\ell\) 为 \(\nu_\ell^{(1)}-\nu_\ell\) 的局部系数。则整份主系数为
\[
 c_W\prod_\ell u_\ell+
       \sum_{\ell\mid qd}\frac{\log\ell}{\ell}\,
                v_\ell\prod_{p'\ne\ell}u_{p'} .                      \tag{5}
\]
在单位格上，这是 \(c_m=c_W-\sum_{\ell\mid m,\,\ell\nmid W}\log\ell/\ell\)。唯一非单位素来自 \(w=\ell s\)，并给 \(2\log\ell\log s\) 的裸权。两种检验也证明了 (5) 在任意进程类的重数。对 \(\ell\mid W\)，固定相容轮已有 \(w,p\) 都是单位，在 \(i\) 上的进一步本原 \(\ell\) 频率为零。

令 \(e_0,e_c\) 表示局部本原相位在 \(w=0,2/5\) 处的值，\(k=v_\ell(q)\)。\(k=0\) 时相位为 1。

| 条件 | \(u_\ell\) | \(v_\ell\) |
|---|---:|---:|
| \(\ell\nmid d,\ k=0\) | \(1\) | \(0\) |
| \(\ell\nmid d,\ k=1\) | \(-e_0/(\ell-1)\) | \(\ell e_0/(\ell-1)\) |
| \(\ell\nmid d,\ k=2\) | \(0\) | \(-e_0/(\ell-1)\) |
| \(\ell\mid d,\ k=0,1\) | \(e_c/(\ell-1)\) | \(-e_c/(\ell-1)\) |

其余格均为零。第三行来自 \(w=\ell s,\ s\not\equiv0\bmod\ell\) 的本原分子和。因此非常值的主分母或为平方自由，或为 \(q=\ell^2r,\ r\) 平方自由且 \((r,\ell)=1\)。后一类带精确系数 \(-e_0\log\ell/[\ell(\ell-1)]\)，且 \(\ell\nmid d\)。

对平方自由 \(r\) 固定 \(g=(r,d)\)。相位在 \(g\) 的素因子上取 \(p=0\) 根，在 \(r/g\) 上取 \(w=0\) 根。系数为 \(1/\varphi(r)\) 乘
\[
 (-1)^{\omega(r/g)}\!\!\sum_{d:(d,r)=g}\!
 \frac{\lambda_d}{\varphi(d/g)}
 \left(c_W-\sum_{\ell\mid d}\frac{\log\ell}{\ell}
                -\sum_{\ell\mid r/g}\log\ell\right).
 \tag{6}
\]
括号内绝对值 \(O_W(L)\)，和的绝对系数 \(O_W(L^2)\)。在 \(q=\ell^2r\) 时，提出平方局部项后，\(r\) 使用相同的两个根和 (6) 去掉括号所得的 \(O_W(L)\) 系数，只对 \(\ell\nmid d\) 求和。此式保留实际标记，平方主项不可并入纯平方自由系数。

## 真实右臂的配对和切尾

记 \(R_0=\exp((\log L)^3)\)。逐频误差 (4) 和小弧取 Bessel，针对每个 \(n,t\) 的任意模长至多 1 的相位，费用
\[
    \ll_W M X^{.9985+(\eta+\kappa)/2}\sqrt J=o(MX/L^4).
\]
这里用 \(\sum_t\|B_{\pm,t}\|_2^2\ll_W XJ\)。先合并标签时直接用 \(\|B_\pm\|_2^2\ll_W XJ\)，不受 \(t\) 上端限制。

主项剪去 \(q>R_0\) 或 \(P^+(q)>Z\)。先看 \((q,t)=1\)。平方自由分母对目标之差 \(h\ne0\) 的 Gram 核由
\[
 O_W(L^4)\sum_{r\ {\rm 被剪}}
 \prod_{\ell\mid r}
 \frac{4}{(\ell-1)^2}
 \begin{cases}
 \ell,&\ell\mid h(5Wh-2)(5Wh+2),\\
 1,&\text{其余}
 \end{cases}                                                     \tag{7}
\]
支配。对角是 \(O_W(L^8)\)。这些是展开 (6) 的两份根相位后，对每个分母的全体既约分子求和所得的 Ramanujan 和。原双根核的非对角剪尾在前系数为 \(L^2\) 时为 \(O_W(L^{-30})\)，所以此处仍为 \(O_W(L^{-28})\)。若 \(q=\ell^2 r\)，平方局部在每一对根选择下是同一相位，因而其平方对应的原分子和为 \(c_{\ell^2}(h)\)。用
\[
 \frac{(\log\ell)^2|c_{\ell^2}(h)|}{\ell^2(\ell-1)^2}
       \le \frac{(\log\ell)^2}{\ell(\ell-1)}.
\]
右侧对 \(\ell\) 可和，在 \(\ell>Z\) 的尾为 \(O((\log Z)^2/Z)\)。若 \(\ell\le Z\) 且 \(q>R_0\)，只需对 \(r>R_0/Z^2\) 使用原 Rankin 尾，额外因子 \(Z^{2/\log L}=O(1)\)。若 \(P^+(r)>Z\)，直接按原大素因子剪尾。这给同阶的总界，\(\ell>Z\) 部分使用未剪的非对角核 \(O_W(L^2J^{O_W(1)})\) 即可。由原伴随进程 \(j=j_t+th\)，对 \((q,t)=1\) 的大筛范数按 \(t\) 相加为 \(O_W(XJ)\)，原因是变短后的长度为 \(O_W(X/t)\) 且 \(X^\kappa Q^2<X\)。乘 \(V\) 的积分即得可求和误差。[两根平方和及 Rankin 切尾](../../normal-sol/39ed-原光滑高壳的补弧与增长双根轮.md) · [真实伴随上的缩短大筛](../../Chen39CompanionFibers.md)

若 \(t\) 恰一次整除 \(q\)，先求模 \(t\) 的全部本原分子。每种根选择都给至多
\(2/t+{\bf1}_{t\mid(n+8)(n+10)}\)，因为 \(j=j_t\bmod t\)。余下的 Fourier 采样在与 \(t\) 互素的分母上，允许其中有另一枚素的平方。令 \(M_t=\#\{n\in E:t\mid(n+8)(n+10)\}\)。未剪 Gram 的平方根以
\(O_W(L^4\|y\|_2+L^2J^{O_W(1)}\|y\|_1)\)
为界，这次 \(y\) 的范数分别为 \(O(\sqrt M/t+\sqrt{M_t})\) 与 \(O(M/t+M_t)\)。右臂大筛至多 \(O_W(XL^2/t)\)。\(\sum_tM_t\ll_W ML\)，\(\sum_{t>Z}1/t^2\ll1/Z\)，故总费 \(o(MX/L^4)\)。

若 \(q=t^2r\)，将本原 \(t^2\) 分子写成 \(a_0+bt,\ 1\le a_0<t,\ 0\le b<t\)。先求 \(b\)，迫使 \(t\mid n+10\)，且给因子 \(t\)。剩下系数的绝对值为 \((\log t)/(t-1)\) 乘 \(r\) 的原双根系数。在右变量 \(h=(j-j_t)/t\) 上，频率为 \(t a/r+a_0/t\)，其中 \((a,r)=1,\ (t,r)=1,\ r\le Q/t^2\)。它们两两不同，既约分母至多 \(Q/t\)，所以合用一次大筛得到 \(O_W(XL^2/t)\)。目标侧逐 \(a_0\) 用未剪 Gram，开平方后多付 \(\sqrt t\)。写 \(M'_t=\#\{n:t\mid n+10\}\)，总费至多
\[
 O_W\!\left(XL^8J^{O_W(1)}
 \sum_{t>Z}\frac{\sqrt{M'_t}+M'_t}{t^{3/2}}\right)
 \ll_W XL^8J^{O_W(1)}
     \left(\frac{\sqrt{ML}}{Z}+\frac{ML}{Z^{3/2}}\right).
\]
原测试相位可以分别依赖 \(n,t,a_0\)。这一平方分母情形用到了真实进程模 \(t\) 的信息。在全标签先相加的版本，只需按全体 \((h,q)\) 做一次大筛，直接用上面 (7) 的全部分母界。

在 \(q\le R_0,\ P^+(q)\le Z\) 上将 \(V(\beta)\) 换回整数窗，并把弧延回一个周期。两核在原弧内相差 \(O_W((1+X|\beta|)/L^2)\)。所有保留分母、分子和系数合计至多 \(X^{o(1)}\)，故这步每目标费用 \(O_W(Q^2X^{o(1)})\)，若逐 \(t\) 支付也有幂次裕量。整数核的 \(L^2\) 弧外尾为 \(O_W(\sqrt{qX/Q}/L^2)\)，以真实右臂的二次范数配对，费用 \(O_W(MX^{1+o(1)}X^\kappa/\sqrt Q)=o(MX/L^4)\)。这样得到物理 \(i=k(n)-j\) 上的一维傅里叶反演。

把全部低素分母补齐到 \(H_Z^2,\ H_Z=\prod_{\ell\le Z,\,\ell\nmid5W}\ell\)。平方自由部分逐点的 Rankin 尾由原 \(u_\ell(i)\) 乘积控制。在原主弧上前系数为 \(O_W(L^2)\)。补轮时任意 \(r\mid H_Z\) 可有 \(\log r\ll Z\)，所以统一粗取 \(O_W(L(1+Z))\)。下述 Rankin 尾可吸收这一固定对数幂。标记平方部分补进的绝对费另至多乘
\[
  \sum_{\ell\mid w,\ \ell\le Z}
      \frac{\log\ell}{\ell(\ell-1)}\,|c_{\ell^2}(i-x_{\ell^2})|
     \le \sum_{\ell\mid w}\log\ell\le \log w ,
\]
其中 \(x_{\ell^2}\) 是 \(w=0\bmod\ell^2\) 的 \(i\) 根。阈值由 \(R_0\) 降为 \(R_0/Z^2\)，在此 Rankin 指数 \(1/\log Z\) 下只费 \(e^2\)。\(\sum_i5^{\omega(w_i p_i)}\ll_W XL^{O(1)}\)，而 \(R_0^{-1/\log Z}\) 小于任何固定的 \(L\) 负次幂。因此补齐在每目标为 \(O_{A,W}(X/L^A)\)。用 \(\sum_t B_{\pm,t}=B_\pm\) 及实际支持不交，该物理界允许在每个 \(n,t\) 单独取绝对值。

## 完成物理小轮及真实粗糙条件

以下三份筛均先用 \(\ell\le Z\) 的偶秩 \(K=2\lceil J^2\rceil\) Brun 上权 \(U_0(p)\)。在 \(\ell>Z\) 的区间，第一份筛对 \(\ell<Y\) 再用同秩的深 Brun。另两份对 \(\ell<X^a\) 使用水平 \(X^\theta\) 的普通 Rosser 上下权。高块系数记 \(\lambda_d^{h}\)。这三份权展开后都满足前面的 \(X^{.08+o(1)}\) 水平，深 Brun 情形甚至只有 \(X^{o(1)}\)。轮内固定素数本来就与 \(p\) 互素。

对每个物理 \(i\) 写 \(h=(w_i,H_Z),\ D_H=H_Z/\varphi(H_Z)\)。令
\[
 m_0'=\sum_d\frac{\lambda_d^h}{\varphi(d)},\qquad
 m_1'=\sum_d\frac{\lambda_d^h}{\varphi(d)}
                          \sum_{\ell\mid d}\frac{\log\ell}{\ell}.
\]
把 (5) 的局部分布条件化到 \(i\bmod H_Z^2\)，在三份筛各自的完整轮上，得到如下物理主核
\[
  \frac{2W}{\varphi(W)}\,\frac{D_H U_0(p_i)}{\log^2 w_i}
 \begin{cases}
     c_{WH_Z}m_0'-m_1', & h=1,\\
     (\log\ell)m_0', & h=\ell\text{ 真素，且 }\ell\parallel w_i,\\
     0, & \text{其余}.
 \end{cases}                                                       \tag{8}
\]
确实，在单位格所有低素的标记差都以负号落在该格，得到 \(c_{WH_Z}\)。在唯一 \(\ell\parallel w\) 的非单位格，\(\nu_\ell^{(1)}\) 在该格的密度是单位格密度的 \(\ell\) 倍，恰与 (5) 的 \(1/\ell\) 抵消。两个不同的非单位素以及平方整除格没有一阶标记。小块 \(d\mid p_i\) 在这个轮上为真正的布尔条件。这个推导只在傅里叶反演中使用 \(H_Z^2\)，GRH 实际应用的模数仍至多 \(W[d,q]\)。

有 \(D_H\ll_W J,\ |c_{WH_Z}|\ll_W J\)。深 Brun 高块的
\[
 m_0'=\prod_{Z<\ell<Y}(1-1/(\ell-1))+O_A(L^{-A})\ll_W J^5/L .
\]
尾由 \((\sum_{\ell<Y}1/(\ell-1))^{K+1}/(K+1)!\) 及更高阶的指数尾支付。Rosser 高块在固定 \(s,a\) 下满足 \(|m_0'|\ll_{s,a,W}\log Z/L\)，由一维筛函数和 Mertens 乘积给出。三者的标记均有绝对界
\[
 |m_1'|\ll_W L\sum_{\ell>Z}\frac{\log\ell}{\ell(\ell-1)}
                   \ll_W L\log Z/Z .
\]
这里先固定 \(\ell\mid d\)，其余模数按 \(\sum_{m\le X}1/\varphi(m)\ll L\) 求和。即使取 \(h=\ell\)，(8) 除去 \(U_0(p_i)\) 后也为 \(O_{s,a,W}(J^7/L^3)\)。

在物理主核内恢复 \(U_0(p_i)\) 为硬小轮，每个 \(n\) 支付 \(O_{A,W}(X/L^A)\)。例如偶秩偏差不超过 \(\binom{\omega_{[2,Z]}(p_i)}{K+1}\)。逐项数除数的进程长度为 \(O_W(X/d+1)\)，其总和为
\(O_W(X(CJ)^{K+1}/(K+1)!+Z^{K+1})\)。
在深 Brun 的**实际左权**中，两个偶秩上权均可同时恢复成相应硬筛。两块偏差的乘积按两组不交的素数展开，取整量至多 \((ZY)^{K+1}=X^{o(1)}\)，主量用上述阶乘界两次。因此乘真实 \(\|B_++B_-\|_\infty\ll_W L^2\) 之后，每个 \(n\) 所有标签的总误差仍小于任意固定的 \(X/L^A\)。两份 Rosser 权的实际夹逼先保持相同的非负 \(U_0\)，只在它乘硬高筛时作该替换。

最后 \(\|B_++B_-\|_1\ll_W XJ/L^2\)。故 (8) 的全部实际 \(n,t\) 配对，单个目标合计至多 \(O_{s,a,W}(XJ^8/L^5)=o(X/L^4)\)。三份有号浅筛卷积在原单位上都有可求和的零主项。[真右权的一范数](../../normal-sol/39ed-原高壳与真左半素的同单位合账.md) · [Iwaniec 的线性筛](https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf#page=7)

## 固定正幂的费用只扣一次

记 \(A_0={\bf1}_{w\ {\rm prime}}\)，则 \(g=D_0-A_0,\ D_0\ge0\)，其中 \(D_0\) 为带 \(2\log r\log s/\log^2w\) 的真实不同双素。写 \(\lambda^-(p)\le S_{\rm high}(p)\le\lambda^+(p)\) 为高块的两个除数和。逐个整数有
\[
 g\lambda^- - A_0(\lambda^+-\lambda^-)
       \ \le\ g S_{\rm high}\
       \le\ g\lambda^+ + A_0(\lambda^+-\lambda^-).                    \tag{9}
\]
两端都乘同一非负 \(U_0\)，再乘同一实际 \(B_{\pm,t}\)。两份 \(g\lambda^\pm\) 的主项在 (8) 已付清。剩下唯一收费的是**真素 \(w\)** 上的筛隙，两个方向各至多扣一次。

对 \(A_0U_0(\lambda^+-\lambda^-)\)，普通真素进程的 GRH 公式与同一 (4) 充分，主分母只有单位母列的平方自由行。其余弧用前文 \(m=1\) 即得。完整小轮核是
\[
 \frac{W}{\varphi(W)} D_H\,
 \frac{{\bf1}_{(w_i p_i,H_Z)=1}}{\log w_i}\,
              (m_+'-m_-').
\]
一维筛给 \(m_+'-m_-'\le (F(s)-f(s)+O_{a,s}(L^{-1/3}))\prod_{Z<\ell<X^a}(1-1/(\ell-1))\)。原轮上 \(W/\varphi(W)=(5W)/\varphi(5W)\)。逐素恢复原双根归一，并用 \(\log p_i=L+O_W(1)\)，得到筛隙的上系数
\[
 \frac{e^{-\gamma}}{a}(F(s)-f(s))
                =\frac{2\rho(s-1)}{\theta}.                          \tag{10}
\]
轮归一剩下的趋零误差乘 \(\mathcal Z_{B_t}\) 仍可合计，原完整 \(\mathcal Z_B(n)\ll_W XJ^3/L^4\)。这个推法把普通母列的天然根和被筛根对调，保留两根 \(w=0,p=0\) 的实际位置。[双根单位与 Dickman 筛隙](../../Chen39RosserLeast.md) · [原窗反向 Mertens 归一](LeftChenSwitch.md)

两臂内 \(\mu(v)\) 分别为 \(-1,+1\)。从 \(\mu(w)\mu(v)\) 换回 \(\mu(wv)\)，任何公共素必须 \(\ell>Y,\ \ell\mid n+2\)。故对全部标签和任意上述硬掩码，每目标只付 \(O_W(J^4L^2(X/Y+1))\)。对已经还原的硬权付这笔账即可。将深 Brun 的实物零主项代入得 (2)，将 (9)、(10) 代入得 (3)。

## 复算范围

在项目根目录运行

~~~powershell
python -B astra-central/pure-reverse-1203/CheckRoughPrimeMobius.py
~~~

Dickman 程序在步长 \(1/16384\) 的网格上使用 \(u\rho(u)=\int_{u-1}^u\rho(v)\,dv\) 与单调性。记 \(j\) 为网格下标、\(m=16384\)，上界用前 \(m\) 个上值之和除 \(j\)，下界用 \(j-m+1,\ldots,j-1\) 的下值之和除 \(j-1\)。所有取整均朝外。程序还验证了 80 份本原局部系数、53,361 个整轮格及小弧、主弧所用的指数不等式。\(X=10^8,\ W=210\) 时对 81 个原目标作有限分拆，测试截点另取 \(13\) 以同时命中真素与真合数，实得 977 与 2,385 个有权行。有限检验覆盖局部代数、两臂及真合数分拆，(2)、(3) 的渐近误差来自本文的解析推导。[有理与整数源码](CheckRoughPrimeMobius.py)
