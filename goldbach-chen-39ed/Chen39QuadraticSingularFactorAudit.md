# 二次位移的四根奇异因子与不同位移数

沿现有同点双伴随和二次转移，记 \(L=\log X\)、\(K=\lfloor X^\kappa\rfloor\)，\(A_i=i(i+1)\)，\(\varepsilon\in\{1,-1\}\) 取原 A/B 方向。记 \(\mathcal R_4=\{0,-2,n,n+2\}\)、\(\mathcal R_6=\{0,-2,-6,-8,n,n+2\}\)，写 \(\nu_{j,\ell}=|\mathcal R_j\bmod\ell|\) 以及
\[
\mathcal S_j(n)=\prod_{\ell>7}\frac{1-\nu_{j,\ell}/\ell}{(1-1/\ell)^j},\qquad j=4,6.
\]
除原有固定幂次例外外，每个冻结窗目标有 \(\gg X\mathcal S_6(n)/L^6\) 个原底点 \(q\)，每个各有 \(\gg K\mathcal S_4(n)/L^4\) 个移动真双陈见证。进一步，每个好目标有 \(\gg K\) 个不同的 \(i\)，且每个这样选出的 \(i\) 至少对应 \(\gg X\mathcal S_6(n)\mathcal S_4(n)/L^{10}\) 个保留原真伴随的底点。以下调用的是 [既有二次转移](Chen39QuadraticChenTransfer.md) 与 [同点双伴随净下界](Chen39SwitchedCompanionCut.md)。

## 真粗支撑和六根容量

原真左转移最后卷积的 \(\nu\) 即 `canonicalGenuine`。其非零支撑同时给 `IsChen p`、`Clean (smallCut (3*N) Q) p`、`Clean (smallCut (3*N) Q) (p+2)`。这里 \(Q\) 先固定，故较大的两个物理尺度和右端的粗界可统一降至同一极小固定正幂。原 A/B 右四式中固定因子 \(5\) 只在一条真实伴随中，对素数大于 7 的粗筛无影响。 [真左卷积的权与计数](Chen39LogSparseTrueLeft.md#从-kn-取得粗供给与除数矩) [canonical 支撑](../tools/QuantRowsToJoint39ExplicitFourier.lean#L214)

原双伴随权的低带六根、高带四根给 \(K_n(T)\gg X\mathcal S_6(n)/(L^4(1+\log L)^2)\)。这是原下界中未丢掉的量。右四根刚性不同，左二根也刚性不同。素数 \(\ell>7\) 的碰根必须整除非零的六个线性差的积，其绝对值为 \(X^{O(1)}\)。取 \(T=L^{B_0}\) 后，\(\ell>T\) 的这类素数倒数和为 \(O(L/(T\log T))\)，故把高带六根与名义四根相比只改变通常二根 Mertens 因子，常数一致于 \(n\)。在左转移中 \(V_w\asymp((1+\log L)/L)^2\)，恢复 \(X\mathcal S_6(n)/L^6\)。始终有 \(\mathcal S_j(n)\gg1\)，因为每个 Euler 因子至少为 \((1-j/\ell)/(1-1/\ell)^j\)。

取 \(U=.01L\) 及 \(m_0=1050\prod_{7<\ell\le U}\ell\le X^{.02}\)。固定一个原细行和目标。每个模 \(m_0\) 的相容细类中，依六式的实际共同粗度作 Brun 上筛，得到统一容量
\[
 \ll\frac{X\mathcal S_6(n)}{m_0 L^6}\prod_{7<\ell\le U}(1-\nu_{6,\ell}/\ell)^{-1}.
\]
这里筛上界降到一个极小固定正幂，端点逐类可取 \(O(X^{1/2})\) 并吸收。允许细类的总数恰为 \((m_0/1050)\prod_{7<\ell\le U}(1-\nu_{6,\ell}/\ell)\)，所以删掉坏类的费用至多是原容量常数乘坏类的条件比例。

## 判别式先去重

原地右数 \(q\) 移到 \(q+\varepsilon A_i\)，原地左数 \(p=n-q\) 同时移到 \(p-\varepsilon A_i\)。对每个 \(\ell>7\)，移动四式的禁根可精确写成
\[
 \rho_\ell(q,n)=\nu_{4,\ell}+G_\ell(q,n),\qquad
 G_\ell(q,n)=\sum_{b\in\mathcal R_4\bmod\ell}
   \left(\frac{1-4\varepsilon q+4\varepsilon b}{\ell}\right).
\]
四个禁式等价于 \(i(i+1)=\varepsilon(b-q)\)，故不同 \(b\bmod\ell\) 的根集必不交，同一个 \(b\) 只算一次。判别式为零时恰有一根。每个 \(G_\ell\) 随 \(q\bmod\ell\) 的无条件均值精确为零，且 \(|G_\ell|\le4\)。去重只依赖固定的 \(n,\ell\)，不依赖 \(q\)。固定小轮之外全有 \(\rho_\ell\le8<\ell\)。因此
\[
 \log V_w(q,n)=\sum_{7<\ell\le w}\log(1-\nu_{4,\ell}/\ell)
       -\sum_{7<\ell\le w}G_\ell(q,n)/\ell+O(1).
\]
固定原轮、令模 \(m_0\) 允许细类等概率。各素坐标独立，\(G_\ell\) 的条件均值绝对值至多 \(24/(\ell-6)\)，因为至多六个 \(q\) 余类被排除。于是小轮和的均值和方差都一致有界。把小轮和超过一个足够大的固定常数的类删去，容量估计保证只删原库存的任意指定固定小比例。

高尾在全部物理整数 \(q\) 上估计，对固定 \(n\) 展开 16 次幂。完整周期主项中的一个素数若只出现一次就均值为零，其余按重数合计为 \(O(XU^{-8})\)。每个有序元组的端点误差至多 \(O(4^{16})\)，因为合模是不同素数的乘积，可由各项分母抵消。总端点 \(O(w^{16})\)，先取大固定 \(Q\) 使 \(w^{16}\le X^{1/2}\)。绝对值超过 1 的 \(q\) 因此至多 \(O(X/L^8)\)，足以丢弃。对剩下的每个 \(q\) 有
\[
 V_w(q,n)\gg\prod_{7<\ell\le w}(1-\nu_{4,\ell}/\ell)
                  \asymp\mathcal S_4(n)/L^4.
\]
末式的统一截尾理由仍是只有整除 \(n(n+2)(n+4)\) 的素数有碰根。应用二次转移的原有联合例外，以及物理窗的 \(O(K^2)\) 端点收缩，即得对每个保留下来的原好目标的逐底点断言。另用直接枚举核对了 \(11\le\ell\le47\) 的每个素数、全部 \((n,q)\bmod\ell\) 和两个方向，共 20,758 次，包含 1,866 次碰根及 2,400 次零判别式。

## 同一目标有正比例的不同位移

把每个原底点与它的真双陈位移组成 \((q,i)\)。两重下界给同一目标至少 \(cK C_n\) 对，其中
\[
 C_n=X\mathcal S_6(n)\mathcal S_4(n)/L^{10}.
\]
舍去 \(i=1,2\) 后下界常数可按一半计，因为每个原底点的位移数趋于无穷。固定 \(i\ge3\) 以后，十个必须粗的式在变量 \(q\) 上的根组是 \(\mathcal R_6\cup(\mathcal R_4-\varepsilon A_i)\)。记
\[
 P_{n,i}=\prod_{a\in\mathcal R_6,,b\in\mathcal R_4}(a-b+\varepsilon A_i).
\]
这是非零整数，且 \(|P_{n,i}|\ll X^{24}\)。同侧固定偏移绝对值至多 8 而 \(A_i\ge12\)，异侧差为 \(\pm n+O(1)\)，大于 \(A_i\)。对 \(\ell\nmid P_{n,i}\)，两组模 \(\ell\) 的根数直接相加，故十根局部积至多原六根局部积与移动四根局部积之积。若 \(\ell\mid P_{n,i}\)，联合根至少留下原六根，故至多多付 \((1-\nu_{4,\ell}/\ell)^{-1}\le1+C/\ell\)。在同一个足够小固定幂粗窗作十根 Brun 上筛，得固定 \(i\) 的底点容量 \(\ll C_n B_i\)，其中
\[
 B_i=\prod_{\substack{\ell>7\\\ell\mid P_{n,i}}}(1+C/\ell).
\]

对 \(i\) 取二阶矩。选 \(Y=c_0\log K\) 使低素数的质数积 \(\prod_{7<\ell\le Y}\ell\le K^{1/2}\)。模 \(\ell\) 的任一因子 \(a-b+\varepsilon i(i+1)\) 至多两根，故 \(P_{n,i}\) 至多有 48 根。低部 \(B_i^2\) 的完全模均值为 \(\prod_{7<\ell\le Y}(1+O(\ell^{-2}))\ll1\)，在完整区间 \([1,K]\) 上端点可按一个额外完整周期上盖。对 \(i\ge3\)，高素因子的总倒数至多 \(O(L/(Y\log Y))=O(1)\)。因此 \(\sum_{3\le i\le K} B_i^2\ll K\)，对 \(n\) 一致。把只有少于 \(cC_n/4\) 个底点的位移全丢去，余下仍有 \(\gg KC_n\) 对。对余下指标集 \(I\)，Cauchy–Schwarz 给 \(\sum_{i\in I}B_i\ll\sqrt{K|I|}\)，与总底点容量比较即得 \(|I|\gg K\)。

## 固定六的局部与联合量词

若同一移动右端 \(q'\) 及其固定右邻 \(q'+6\) 同时来自 canonical 粗陈权，右四式模 5 迫 \(q'\equiv1\bmod5\)。若左 \(p'=n-q'\) 也来自同一类权，则 \(n\not\equiv1,4\bmod5\)。因此原目标 \(n\equiv16,4\bmod30\) 两行无法由这种三锚支撑覆盖。对余下三行，B 支负向可选 \(i\equiv1,3\bmod5\)，A 的 \(28\bmod30\) 行必须改为负向，可选 \(i\equiv2\bmod5\)。其余三轴定轮素数 \(2,3,7,11,13\) 取 \(i\equiv0\)，原六式在这些模上已为单位。三个基点 \((q,q+6,p)\) 落在固定差二维平面，现有三轴 Fourier 的环境异常集足以覆盖整张平面。若要五个公差 6 的真素中心都处于增长窗，模 5 已覆盖全部五类。三个公差 6 的 canonical 粗陈中心连同各自加二也已覆盖模 5。普通真陈允许伴随有固定 5，因而原题不受后一排除。

按窗口内同一底点的二次索引差回到 6 也只剩固定少数索引。正索引解 \(A_i-A_j=6\) 只有 \((i,j)=(3,2)\)，若另许 \(j=0\) 有 \((2,0)\)。正比例位移数不控制这些固定索引。现有公开 GitHub 以 `39ed` 查到的 PR #7246 使用固定小见证 5、11 给部分目标下界，也给模数可变见证与待证逆矩。PR #6287 的差六计数到固定有限前缀，渐近估计列为提案。两者都未给出冻结目标所需的幂次例外下界。 [PR #7246](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7246) [PR #6287](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6287)
