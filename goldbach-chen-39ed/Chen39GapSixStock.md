# 39ed 的差六素数对与三条陈伴随

记 \(C(m)\) 表示 \(m\) 是素数且 \(\Omega(m+2)\le2\)，素因子按重数计算。对每个 \(n\)，记 \(R(n)\) 为所有满足 \(p+q=n,\ C(p),C(q),C(q+6)\) 的有序对数。原题要求某个固定 \(\delta>0\)，使每个充分大的 \(X\) 在 \(X+\lfloor X/2\rfloor<n\le2X,\ n\equiv4\bmod6\) 中只有 \(O(X^{1-\delta})\) 个 \(R(n)=0\) 的目标。[冻结题面](../public/statement.txt)

## 在原题全部右端上精确计数

对 \(m\ge2\) 令 \(r=P^-(m),\ s=m/r\)。定义 \(H(m)\) 为条件 \(s\ne r,\ (\max(s-r,0))^2\le r\) 的指示，置 \(H(0)=H(1)=0\)。真素数全部通过。通过的合数恰有形如 \(rs\) 的两个不同素因子，满足 \(r<s,\ (s-r)^2\le r\)。确实，若 \(s\) 合成，则其所有素因子至少为 \(r\)，所以 \(s\ge r^2\)，与间距限制矛盾。

对奇数 \(q\)，若 \(H(q)H(q+6)=1\)，则这两数至少有一个是真素数。若两者均合成，将奇因子对的平均数和半差分别记为 \((A,i),(B,j)\)。有
\[
 q=A^2-i^2,\qquad q+6=B^2-j^2,\qquad
 A,B\ge5,\quad 4i^2\le A,\quad 4j^2\le B .
\]
若 \(B>A\)，则 \(A+B\le B^2-A^2=6+j^2-i^2\le6+B/4\)，矛盾。若 \(A>B\)，则 \(A+B\le A^2-B^2=i^2-j^2-6\le A/4-6\)，也矛盾。若 \(A=B\)，则 \(i^2-j^2=6\)，平方模 4 不允许。合数通过时莫比乌斯函数值为 \(+1\)，素数的函数值为 \(-1\)，故在每个奇数上有精确等式
\[
 -H(q)H(q+6)\bigl(\mu(q)+\mu(q+6)\bigr)
 =2\,\mathbf1_{\{q,\ q+6\ {\rm prime}\}}. \tag{1}
\]
[Lean 的间距证明](Chen39GapSixMoebius.lean#L65) · [逐点等式](Chen39GapSixMoebius.lean#L90)

令 \(S_n=\{q\le n:q\ {\rm odd},\ C(n-q),\ \Omega(q+2),\Omega(q+8)\le2\}\)。对 \(q\in S_n\) 求和，式 (1) 左边正好是 \(2R(n)\)。唯一可能为素数的偶数 \(q=2\) 给出 \(q+6=8\)，所以没有损失。这个等式不要求选轮、平方自由或 \(q\) 与 \(n\) 数量级相同。若去掉因子间距并让任意异素数乘积通过，\(406=197+209\) 提供一个反例。三个伴随 \(199,211,217=7\cdot31\) 均合格，但 \(209=11\cdot19,\ 215=5\cdot43\)，该项会给出 \(-2\)。[原题表示的精确总数与正性](Chen39GapSixMoebius.lean#L134)

还有无符号计数的误差上界。把 \(H\) 加上 \(\max(s-r,0)\le g\) 得 \(H_g\)，所有素数仍通过。对 \(n\le2X,\ g\ge2\)，一致地有
\[
 0\le \sum_{q\in S_n}H_g(q)H_g(q+6)-R(n)
 \ll \frac{\sqrt X\,\min(g,X^{1/4})}{(\log X)^2}. \tag{2}
\]
令 \(Z=\lceil\sqrt{2X+6}\rceil\)。每个多计点有一个合数端 \(r(r+d)\)，其中 \(r,r+d\) 是奇素数，\(r\le Z,\ 2\mid d,\ 0<d\le G=\min(g,\sqrt Z)\)。对每个 \(d\)，均匀素数对上筛给出至多 \(O(Z\,\mathfrak S(d)/\log^2 Z)\) 个 \(r\)，其中 \(\mathfrak S(d)=\prod_{\ell\mid d,\ell>2}(1+1/(\ell-2))\)。展开乘积并数倍数，得 \(\sum_{1\le d\le G}\mathfrak S(d)\le G\prod_{\ell>2}(1+1/(\ell(\ell-2)))\ll G\)。每个合数端至多产生两个 \(q\)。取 \(g=2\)，只差 \(O(\sqrt X/\log^2X)\)；取原来的 \(H\)，只差 \(O(X^{3/4}/\log^2X)\)。式 (2) 是纸面推论。要靠它完成整题，须在实际 \(S_n\) 上证明无符号计数超过多计上界，或者直接证明式 (1) 的和为正，并满足原题例外界。[项目中的均匀素数对上界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5b207a3607ea342642d1290004ec80b50a065668/lean/Conjectures/Goldbach/DynRobustArrivals.lean#L2632)

## 五个目标余类中的实际候选

令 \(I=(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]\)，取 \(5u-8,5u-2\in I\)。在每行选真素数 \(u\)，取 \(p=n-q\)。下表中的余数是 \(q\bmod1050\)。

| \(n\bmod30\) | \(q\) | 固定的右伴随 | 另一右伴随 \(v\) | 通常余数 | 换用的余数 |
|---|---|---|---|---:|---|
| 4、16、28 | \(5u-8\) | \(q+8=5u\) | \(5u-6\) | 347 | \(n\bmod7=2,4\) 取 647 |
| 10、22 | \(5u-2\) | \(q+2=5u\) | \(5u+6\) | 353 | \(n\bmod7=1,3\) 取 653 |

对模 1050 的 175 个目标类，表内 \(u\equiv71\) 或 \(131\bmod210\)。强制素因子 5 只出现一次，\(p,p+2\) 避开轮中的素数。对每个 \(\ell>7\)，\(u\mapsto q\) 是双射，正向与反换的共同低根均来自同一个集合 \(\{0,-2,-6,-8,n,n+2\}\)。计其实际并的大小为 \(\nu_\ell(n)\)，则相对于所在的真素母列，生存因子是 \((\ell-\nu_\ell(n))/(\ell-1)\)。在反换 \(v\) 的坐标中，A 支的其余右根为 \(-6,2,-4\)，B 支为 \(6,8,2\)。正向 \(u\) 窗长是反向积窗的五分之一，\(\varphi(1050)=5\varphi(210)\) 给出同一归一。由此在每个表内轮上重作六根相对下筛，保留左端粗筛的实际根碰撞。只用右端四根的总数下界不能推出这个逐目标供给。[轮相容性](Chen39GapSixStock.lean#L17) · [真素母列与反换的推导](astra-central/right-core-1203/TrueCofactorRightSupply.md)

逐轮固定含真 \(u\)、平方自由、\(v\in P_2\) 和两中心粗筛的右端集合，再对各轮转移到 \(C(n-q)\)。输入是上述六根相对供给；最终取有限个轮例外集之并。因此在纸面筛的分布输入下，存在 \(\rho>0\)，每个充分大的 \(X\) 中除去 \(O(X^{1-\rho})\) 个原目标后，每个 \(n\) 有 \(\gg X/\log^6X\) 个不同的 \(q\)，使 \(C(n-q),\Omega(q+2)\le2,\Omega(q+8)\le2\) 在同一点成立。旧参数 \(a=.092,c=.0045\) 还给两中心的因子数各至多 12、合计至多 21。[相对供给到真陈左端的 Lean 接口](../tools/Chen39DHRSevenTransfer.lean#L63) · [原分布估计与有理证书](astra-central/evening-1202/SamePointSieve.md)

若只要求两中心的最小素因子均大于 \(X^c\)，可删去两项中心因子数扣费和主伴随的近平方带扣费。保留真 \(u\) 的正向项，主伴随 \(v\in P_2\) 的半标记，以及在真实素积母列上的反转扣费。即使 \(v\) 仍为四因子，也按原覆盖的四素余项支付。取 \(a=.092,\ L_0=.299,\ D=.49998\)。下表为转移前归一主项的 \(10^{-12}\) 单位，正项向下取整，扣费向上取整。

| 同时截止 \(c\) | 网格 | 正向基项 | 半标费 | 反换费 | 三素 Type II 节约 | 按各列保守相加 |
|---:|---:|---:|---:|---:|---:|---:|
| .0061 | 20000 | 998626556000 | 710383020918 | 288192356677 | 0 | 51178405 |
| .0065 | 40000 | 998549005000 | 713726499449 | 289165198930 | 4541042234 | 198348855 |

第一行用普通半级的素数和定阶素积分布。第二行在真实的带标记三素分片上使用双模 Type II，在端点 \(\beta=1/2\) 双素终段节约为零。两行保留三个真实陈伴随。若在 \(w=5u-2\) 上集中筛力，另一份计算可保留 \(w\in P_{10}\)，其归一下界为 \(0.005803996534\)。这一限制来自另一组参数。[双截止向外取整程序](../tools/CheckChen39GapSixStock.py) · [三素分层](astra-central/weight-part/Chen39TripleSwitchLayers.md) · [指定中心的证明与证书](normal-sol/39ed-双向P12的中心与共标.md)

在任何一行同时截止的真实候选上，取 \(K=\lfloor\sqrt{X^c/2}\rfloor\)，对充分大的 \(X\) 有 \(1\le K,\ 2K^2<P^-(q(q+6))\)。既有的余因子测试 \(B_K(q(q+6))\) 恰好判定 \(q,q+6\) 都是素数。现有供给下界尚未计入这最后一次测试。[同点等价与例外传递](Chen39GapSixStock.lean#L34) · [余因子测试的定义](Chen39AffinePairTest.md#小阈值直接计数两枚素数)

## 上游结果与核验

12 月 3 日核对的项目提交为 \(\mathtt{5b207a36}\)。大位移莫比乌斯定理在其狄利克雷零点前提下处理素数 \(p\le x\) 上的 \(\mu(p+h)\)，范围是 \(x\le h\le2x\)。式 (1) 的权含 \(H(q)H(q+6)\) 及依赖 \(n\) 的三个陈伴随，目前没有适用于这个权的上界或主项。项目还给出了单个移位陈筛在非负权下的有限下筛不等式；要应用到真实候选，仍须估计同一权的各扣费。[大位移定理的最终声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5b207a3607ea342642d1290004ec80b50a065668/lean/Conjectures/Goldbach/MoebiusShiftedPrimesLargeShift.lean#L29627) · [移位陈筛](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5b207a3607ea342642d1290004ec80b50a065668/lean/Conjectures/TwinPrimes/ShiftedChenSwitching.lean#L73)

官网母题已有普通哥德巴赫表示的幂次例外结果。把这个表示升为三个实际陈素数的估计仍开放。另三个分窗命题中，左半窗、左三分之一窗都可取新尺度 \(Y=X+\lfloor X/2\rfloor+1\) 覆盖整个原右窗；右三分之二窗在原尺度已覆盖。三个命题当时均待证。[分窗覆盖的 Lean 证明](Chen39GapSixStock.lean#L132) · [官网 39ed 状态](https://www.goldbach.tech/api/task?lemma=L-goldbach-cut-39ed11f55ca954f1bb1e72b3)

复算程序在 \(q\le10^6\) 的所有奇数上得到两端均过 \(H\) 的双素 16,386 对，以及恰一端为素的 213 对，式 (1) 逐项成立。对全部 \(0\le n\le1200\)，比对了 3,862 组真实有序表示。在 \(X=10^6\) 的 10,000 个原窗目标中，另按 \(c=.0045\) 逐点选允许的最大整数 \(K\)，17,715 个物理候选中命中 1,691 组，逐目标与直接试除相同。不同实验的采样范围分别如上。[整数复算程序](../tools/CheckChen39GapSixStock.py)

脚本的 `--print-frozen-audit` 选项从官网原文件直接抽取命题和例外集声明，生成 Lean 核验。命题与式 (1) 的幂次例外形式等价。该核验及本轮 15 条公开引理均只依赖 Lean 的标准公理。[与幂次例外界的等价](Chen39GapSixMoebius.lean#L165)

~~~powershell
python -B ../tools/CheckChen39GapSixStock.py
python -B ../tools/CheckChen39GapSixStock.py --certificate --c .0061 --grid 20000 --minimum .0000511784
python -B ../tools/CheckChen39GapSixStock.py --certificate --type-ii --c .0065 --grid 40000 --minimum .0001983488
~~~
