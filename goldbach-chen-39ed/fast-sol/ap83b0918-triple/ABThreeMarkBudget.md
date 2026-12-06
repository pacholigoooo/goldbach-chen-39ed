# 39ed A/B 实际双素权的三标负域

## 恰三标的精确形状

仍用共同原窗 \(I=(L,U]\)、长度 \(H=X/120+O(1)\)，以及
\(b_A=w(5u-8)w(5u-2)\)、\(b_B=w(5u-2)w(5u+4)\)。
令 \(P\asymp(\log X)^{12}\)，\(Y=P/a_0\) 取已经接入原硬主弧投影的截断，
记 \(\lambda=\log Y\asymp\log P\)。
小轮 \(M=\prod_{p\le z}p,\ z=c_0(\log P)^{1/80}\)。
只考虑 \((u,M)=1\) 且在 \(z<p\le Y\) 中恰有三枚素因子
\(p_1<p_2<p_3\)。三个实际标签之外的素因子仍由原投影决定。
记其指数为 \(a=\log p_1/\lambda,\ b=\log p_2/\lambda,\ c=\log p_3/\lambda\)，
\(s=a+b+c\)。定义归一核
\[
 \mathcal K(u)=\frac M{\varphi(M)}
        1_{(u,M)=1}\,K_Y^{(M)}(u).
\]
旧小轮归约和下述上界始终实用 \(b_A,b_B\) 两个同点真素测试。
[原硬主弧的小轮归约](CentralBandSignedBudget.md)

令 \(B=p_1p_2p_3\)。精确除数式为
\(K_Y^{(M)}(u)=\sum_{d\mid B}\mu(d)A_{MB}(Y/d)\)，其中
\(A_m(T)=\sum_{n\le T,(n,m)=1}\mu^2(n)/\varphi(n)\)。
对 \(m=MB\) 有一致展开
\[
 A_m(T)=\frac{\varphi(m)}m(\log T)_+
    +O((1+\log(2z))^2)\qquad(T>0).
\]
确切地，把 \(1_{(n,m)=1}\mu^2(n)n/\varphi(n)=1*g_m\) 作卷积。
在不整除 \(m\) 的素数处，\(g_m(p)=1/(p-1)\)、\(g_m(p^2)=-p/(p-1)\)；
在整除 \(m\) 的素数处，只需 \(g_m(p)=-1\)。
于是 \(\sum |g_m(n)|/n\ll\log(2z)\)，而绝对对数一阶矩多付
\(1+\sum_{p\mid m}\log p/p=O(\log(2z))\)。对 \(T\ge1\) 作调和和展开，
尾部 \(\log T\sum_{n>T}|g_m(n)|/n\) 也由对数一阶矩支付。
\(T<1\) 时两主项都为零。由于 \(M/\varphi(M)\ll\log(2z)\)，可得
\[
 \mathcal K(u)=
 \lambda\left(\prod_{j=1}^3(1-1/p_j)\right)F(a,b,c)
   +O((1+\log(2z))^3),
\]
其中
\[
 F=1-(1-a)_+-(1-b)_+-(1-c)_+
     +(1-a-b)_++(1-a-c)_++(1-b-c)_+-(1-s)_+ .
\]
对 \(0<a\le b\le c\le1\)，精确有
\[
 \boxed{\quad F_-=\max(0,\min(a,1-c,s-1,2-s)).\quad}                   \tag{1}
\]
当 \(s\le1\) 时 \(F=0\)。当 \(s>1\) 时，按有三个、两个、一个、零个
二标和不超过 1，\(F\) 依次为 \(1-s,-a,c-1,s-2\)。
各式分别给出 (1) 相应的最小值。尤其负域含在 \(1<s<2,\ c<1\)。
[精确实数恒等式的 Lean 源码](source/Chen39ABThreeMark.lean#L15)

## 可无条件扣除的实际边带

使用已得的一侧真素对模式转移。它对任何只依赖 \(p\le P\) 的
低素数整除模式的 \(0\le f\le P^A\)，以及任意 \(J\subseteq I\)，
给 \(\sum_J b_i f\ll_A |J|\mathbb E_* f+O_A(X^{1-\eta})\)，可取
\(\eta=10^{-6}\)。模型在每个素数按实际两式允许根均匀。它适用于
截断、轮模与 \(\epsilon\) 随 \(X\) 变化的下述指标。
[真实模式转移与余项](Chen39CentralNegativeTail.md)

在 \((u,M)=1\) 上指定这三枚且没有别的 \(p\le Y\) 标签，模型概率是
\[
 \Pi(Y)\prod_{j=1}^3\frac{\omega_{p_j}}{1-\omega_{p_j}},
 \qquad \Pi(Y)=\prod_{p\le Y}(1-\omega_p)\asymp 1/\lambda,\qquad
 \frac{\omega_{p_j}}{1-\omega_{p_j}}=\frac1{p_j-3}.
\]
两支参数相同。乘 \(\lambda F_-\) 后，只需估计按 \(1/(p_1p_2p_3)\)
计权的有序指数和。上述点态误差在整个恰三标有
\(O((1+\log\lambda)^6/\lambda)\) 的模型均值。
这是因为恰三标概率 \(\ll(1+\log\lambda)^3/\lambda\)，
再乘 \(O((1+\log(2z))^3)\)。

先考虑最小标签指数 \(a\le\epsilon\)，\(0<\epsilon\le1/4\)。
由 \(F_-\le a\)，对固定 \(a\) 只需另两枚标签在 \(a+b+c>1\)
上的倒数和一致有界。若 \(b\ge1/4\)，两个指数均至少 \(1/4\)，
各自倒数和 \(O(1)\)。若 \(b<1/4\)，由排序得 \(c>1-2b\ge1/2\)，
故 \(c\) 的倒数和 \(O(b+\lambda^{-1})\)。再用
\(\sum_{p\le Y^{1/4}}(\log p)/p\ll\lambda\) 和 Mertens，
对 \(b\) 求和仍为 \(O(1)\)。
最后最小标签的和为
\(\lambda^{-1}\sum_{p_1\le Y^\epsilon}(\log p_1)/p_1\ll\epsilon\)；
若 \(Y^\epsilon<2\)，该和为空。于是得到真正的真权界
\[
 \sum_{\substack{u\in I,\ (u,M)=1,\ \text{恰三标}\\ a\le\epsilon}}
        (b_A(u)+b_B(u))\,\mathcal K(u)_-
 \ll \epsilon X + X\frac{(1+\log\lambda)^6}{\lambda}+X^{1-\eta}.       \tag{2}
\]
这是原窗中的实际负债，可直接扣掉。其中 \(\epsilon\) 可趋于零，
例如 \(\epsilon=\lambda^{-1/10}\)，可去掉最小标签不超过 \(Y^{\lambda^{-1/10}}\) 的全部
恰三标负质量。
[区间素数倒数与 \(\log p/p\) 界](../ChenPrimeBandHarmonics.lean#L66)

同一方法还给另外三条边。令 \(L_\epsilon=1+\log(1/\epsilon)\)。
以 \(F_-\le\min(a,\epsilon)\) 替代上一证明中的 \(a\)，并用
\(\sum_{p\le Y}p^{-1}\min(\log p/\lambda,\epsilon)\ll\epsilon L_\epsilon\)，
三条边各自可先取统一 \(O(X\epsilon L_\epsilon)\)。
若另外用区间带宽，则它们分别满足下表。表中数值是除去公共误差
\(O(X(1+\log\lambda)^6/\lambda+X^{1-\eta})\) 后、再除以 \(X\) 的上界。

| 真负域的边带 | 可付上界 |
| --- | --- |
| \(1-c\le\epsilon\) | \(O(\epsilon(\epsilon+\lambda^{-1})L_\epsilon^2)\) |
| \(0<s-1\le\epsilon\) | \(O(\epsilon^2 L_\epsilon^2+\epsilon L_\epsilon(1+\log\lambda)/\lambda)\) |
| \(0<2-s\le\epsilon\) | \(O(\epsilon(\epsilon+\lambda^{-1})L_\epsilon)\) |

第一行固定 \(c\)，写 \(\delta=1-c>0\)。要求 \(s>1\) 迫使 \(b>\delta/2\)，
于是 \(b\) 的倒数和为 \(O(1+\log(1/\delta))\)，\(a\) 的
\(\min(a,\delta)\) 之和为 \(O(\delta(1+\log(1/\delta)))\)。
两者相乘对 \(0<\delta\le\epsilon\) 由
\(O(\epsilon L_\epsilon^2)\) 控制，再乘 \(c\) 带倒数和 \(O(\epsilon+\lambda^{-1})\)。
当 \(\delta=0\) 核的模型负部为零。
第二行固定 \(a,b\) 后 \(c>1/3\)，可用带宽 \(\epsilon\)。
若 \(b<1/4\)，\(c>1-2b\) 同时给宽度 \(2b\)。合起来是
\(O(\min(\epsilon,2b)+\lambda^{-1})\) 的倒数和。
对 \(b\) 之和至多 \(O(\epsilon L_\epsilon+(1+\log\lambda)/\lambda)\)，
再乘 \(a\) 的 \(\min(a,\epsilon)\) 和。
第三行由 \(s\ge2-\epsilon,\ c\le1\) 得 \(b\ge(1-\epsilon)/2\ge3/8\)，
所以 \(b\) 倒数和有界，而 \(c\ge b\) 的带宽 \(\epsilon\) 给
\(O(\epsilon+\lambda^{-1})\)，然后同样求 \(a\) 的和。
这里 \(\epsilon\lambda<\log2\) 时，Mertens 和
\(\log\lambda\ll1+\log(1/\epsilon)\) 给同样的统一界。

因此恰三标的未付部分可以限制到
\(a>\epsilon,\ c<1-\epsilon,\ 1+\epsilon<s<2-\epsilon\)。
这些是对实际真权的上筛支付，可与少标的非负主项直接合并。

## A/B 同点与非零移位的实际交数

同一个 \(u\) 上两支共用 \(5u-2\)。交集要求三枚真素
\(5u-8,5u-2,5u+4\)。定义 \(b_\cap(u)=\min(b_A(u),b_B(u))\)，
逐点有 \(b_A+b_B=\max(b_A,b_B)+b_\cap\)。
对任何子区间 \(J\subseteq I\)，记长度 \(T\)，有对真交集的加权界
\[
 \sum_J b_\cap\ll T/\log X+X^{1/6},\qquad
 \sum_J b_\cap\,|\mathcal K|^2
       \ll T\log P/\log X+X^{1/6}.                                   \tag{3}
\]
三式对 \(p\ge7\) 有三枚互异非零根。
条件于三式局部允许类，\(p\ge7\) 的标记概率为 \(1/(p-3)\)，
所以 \(K_p\) 的均值为 \(-3/((p-1)(p-3))=O(p^{-2})\)，二阶矩为 \(1/p+O(p^{-2})\)。
低模型条件于 \((u,M)=1\) 的概率 \(\asymp1/\log(2z)\)，
与 \(p>z\) 的核独立。核的二阶 Euler 上界为
\(O(\log(2P)/\log(2z))\)。
乘 \((M/\varphi M)^2\) 后归一核全模型二阶矩仍为 \(O(\log P)\)。

由低模型转回整数时，直接复用低高两段法。只把每个高筛模数 \(h\) 的根数
\(2^{\omega(h)}\) 改成 \(3^{\omega(h)}\)。
\(\mathcal K\) 增加的轮模周期 \(M\le P^{o(1)}\) 和
前系数 \(O(\log(2z))\) 都进入低项的 \(X^{o(1)}\)。
取同一个 \(X^{1/8}\) 高支撑，CRT 绝对误差和为 \(X^{1/8+o(1)}\)，
因为 \(3^{\omega(h)}\le\tau_3(h)\)。
三维筛密度为 \(\asymp(\log X)^{-3}\)，恢复
\(b_\cap\le(\log(2X))^2\) 得 (3)。由 Cauchy–Schwarz，原窗
\[
 \sum_I b_\cap|\mathcal K|\ll
       \frac{X\sqrt{\log P}}{\log X}+X^{1/6}\sqrt{\log P}=o(X).
\]
因此在实际投影的有符号质量及三标负质量中，可把 \(b_A+b_B\) 换成
\(\max(b_A,b_B)\) 至 \(o(X)\)。在 \(E_A+E_B\) 的还原中仍扣 \(2\sigma H\)。
去重复的改变量已经是 \(o(X)\)，由此不能产生线性三标节余。
[加权两段法的完整 CRT 证明](CoreMajorDenominatorBands.md#L53)

若比较 \(A(u)\) 与 \(B(u+h)\)，\(h\in\mathbb Z\setminus\{0\}\)，
在 \(J=I\cap(I-h)\) 中四个偏移
\(-8,-2,5h-2,5h+4\) 两两不同。奇 \(h\) 时两端不能同时为奇，故交集为空。
偶 \(h\) 时，对 \(p\ge7\) 的四根数如下。

| 条件 | 根数 |
| --- | --- |
| \(p\mid5h+6\) | \(2\) |
| \(p\mid h(5h+12)\) | \(3\) |
| 其余 | \(4\) |

这些条件互斥。相对满四维的 Euler 损失最多
\[
 \Pi(h)=
 \prod_{\substack{p>5\\p\mid 5h+6}}(1-1/p)^{-2}
 \prod_{\substack{p>5\\p\mid h(5h+12)}}(1-1/p)^{-1}
 \ll (1+\log\log(10+X))^2
\]
对 \(|h|\le H\) 一致。前半来自
\((1-\nu/p)/(1-4/p)=(1-1/p)^{-(4-\nu)}(1+O(p^{-2}))\)，
后半用 \(|h(5h+6)(5h+12)|\ll (1+|h|)^3\) 的素除数乘积上界。
同一个整数筛给四真素交数
\(O(T\Pi(h)/(\log X)^4+X^{1/6})\)。
若乘 \(b_{h,\cap}(u)=\min(b_A(u),b_B(u+h))\) 和 \(|\mathcal K(u)|\)，
也有
\[
 \sum_{u\in J} b_{h,\cap}(u)|\mathcal K(u)|
 \ll (T\Pi(h)/(\log X)^2+X^{1/6})\log P.
\]
对应低模型在 \(p\ge7\) 的 \(0\) 根允许时，
\(m_p=O(p^{-2}),\ v_p=1/p+O(p^{-2})\)，在不允许时
\(m_p=1/(p-1),\ v_p=1/(p-1)^2\)。
故 \(p>z\) 的模型二阶积至多 \(O((\log P/\log(2z))^2)\)。
可直接粗去小轮指标，再乘 \((M/\varphi M)^2\)，得 \(O((\log P)^2)\)。
CRT 的余项换为 \(4^{\omega(h_0)}\)，用 \(\tau_4(h_0)\) 求和；
\(\Pi(h)\) 同时控制低高密度的乘积。
对双素对数权恢复只乘 \((\log(2X))^2\)，Cauchy–Schwarz 即得所示真权界。
这一移位上界只计交集，单支负质量仍保留各自原窗。
[素除数的局部乘积界](../ChenQuadLocalLoss.lean#L40)

## 平移、反射和轮模比较

要让两支较小素数相同，须 \(5u-8=5v-2\)，推出 \(v=u-6/5\)，无整数解。
反转并取两枚的相反数，则有 \(v=4/5-u\)，也无整数解。
模 \(p\ge7\) 时 A、B 的两根分别为 \(\{8/5,2/5\}\) 与
\(\{2/5,-4/5\}\)。两根组共用 \(2/5\)，允许类的各单侧差恰有一个，
并且都不是标记类 0。若要求仿射双射还固定标记类 0，
它须写成 \(u\mapsto \alpha u\)。按两种根配对，
分别有 \(8\alpha=2,\ 2\alpha=-4\)，或 \(8\alpha=-4,\ 2\alpha=2\)。
前者迫使 \(p\mid18\)，后者迫使 \(p\mid12\)，均不可能。
因此局部标记概率相同，而不存在保护三标坐标的这种平移或反射传输。
两支权在同一点乘同一个核，符号一致。
[整数平移、反射与非零偏移不碰撞](source/Chen39ABThreeMark.lean#L77) ·
[局部配对同余的反证](source/Chen39ABThreeMark.lean#L88)

本轮纸证支付的是恰三标的上述边带，三标内域的联合真差六负质量仍需独立输入。
这些上筛对真权使用单侧比较，未假定真素对等分布。
五条有限声明用 Lean 4.36.0、`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`
严格编译通过，仅使用标准公理。解析转移与实体交数上界为本纸证。
