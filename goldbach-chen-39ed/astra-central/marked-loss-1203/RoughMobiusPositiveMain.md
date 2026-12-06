# 真素 \(q\) 的三粗母集上一笔可测的长 Möbius 和

取 \(q\equiv647\bmod1050,\ q,q+6\in(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]\)。记 \(L=\log X,\ J=1+\log L,\ R=\lceil20\log J/\log\log J\rceil,\ z=X^{1/[100(R+1)]}\)。在原母集 \(F\) 中，\(q\) 是素数，\(t=q+6,\ q+2,\ (q+8)/5\) 的最小素因子均大于 \(z\)。以下可固定任意相容的 \(m\le L^A\) 余类，也可再对 \(p=n-q,p+2\) 在 \(7<\ell\le L^B\) 上排根，\(A,B\) 固定，目标仍在原相容轮。固定格中满足这些条件的集合仍记作 \(F\)，并删去 \(t\) 的平方因子。除去上端平移的至多六个整数没有渐近影响。[母集、窗与逐类 BV](../../Chen39PrimeWheelCalibration.md#真素数母集的逐类估计)

令 \(y=X^{1/(\log R)^4},\ D=X^{1/2-3/\log R}\)，只论充分大 \(X\)，置
\[
 F_y=\{q\in F:P^-(t)>y\},\qquad
 W_d(t)=\sum_{e\mid t}\mu(e)\max(0,\log(d/e)).
\]
对每个固定 \(C>0\)，下列估计在上述原格中一致成立
\[
\begin{aligned}
\sum_F W_D(t)&=(e^\gamma+O_C(R^{-C}))\,|F|\log z,\\
\sum_{F_y}W_D(t)&=(e^\gamma+O_C(R^{-C}))\,|F|\log z,\\
\frac{|F_y|}{|F|}&=\frac{(\log R)^4}{100(R+1)}(1+O_C(R^{-C})).
\end{aligned}                                                        \tag{1}
\]
这里的 \(\gamma\) 是 Euler 常数。第一行给短除数和的正主项。在被删的壳 \(F\setminus F_y\) 上，\(z<\ell\le y\) 中必有一个真素因子整除 \(t\)。平方自由的 \(t>1\) 满足精确的补除数恒等式
\[
              \Lambda(t)=W_D(t)-\mu(t)W_{t/D}(t).                   \tag{2}
\]
这是把 \(\sum_{e\mid t}\mu(e)\log(D/e)\) 的长除数换成 \(t/e\) 所得。因此该**实际无权合数壳**的长有号和满足
\[
 \left|\sum_{F\setminus F_y}\mu(t)W_{t/D}(t)\right|
                     \ll_C R^{-C}|F|\log z .                         \tag{3}
\]
式 (3) 控制先按同一个 \(q\) 加总后的符号。余下的 \(F_y\) 虽然只占 (1) 末行所给的比例，单个真半素在其中仍可能贡献与 \(L\) 同阶的长权。

## 真实进程上的短和

令 \(x=z\) 或 \(y\)。在 \(F_x\) 中只会出现 \(P^-(e)>x\) 的 \(e\mid t\)。它与原轮、外进程模、所有当前筛根的素数互素。指定 \(e\mid t\) 时，真 \(q\) 的类为 \(-6\bmod e\)，是可逆类。以普通素数 BV 同时对 \(e\) 及低筛模分布。当前低部条件是每枚素数上的实际禁根并集，包含目标的两低根。模型在 \(e\) 处恰乘 \(1/\varphi(e)\)。

可用原母集的二分对数块及相邻阶 Bonferroni 权，把初阶改成 \(\lfloor c(\log R)^3\rfloor\)，其中 \(c>0\) 固定且足够小。按最大截止 \(y\) 分块。每块至多五个禁根，根数变化不破坏有界的块概率和。整个低筛模支撑至多 \(X^{1/\log R}\)，模型上下差相对 \(O_C(R^{-C})\)，可事先把 \(C\) 取任意大。乘上外签名模与 \(e\le D\) 后仍在 \(X^{1/2-1/\log R}\) 内。对固定 \(m\le L^A\)，先扣除已由该类确定的低素根，遇到不相容进程则不作归一。CRT 类数及各模分拆至多固定除数幂，\(e\) 的大小只多一份 \(O(L)\) 权，带最大可逆类的普通 BV 把其总绝对余项控制为任意 \(O_K(X/L^K)\)。用带符号的 \(\mu(e)\) 时，先以正的上下权之差夹住误差，再对 \(|\mu(e)|\) 求和。所需相对精度放大至多
\[
 \frac{L}{\log x}\sum_{\substack{e\le D\\P^-(e)>x}}\frac{\mu^2(e)}{\varphi(e)}
                         \ll (L/\log x)^2 .
\]
两种 \(x\) 下均只损 \(R\) 的固定次幂。低根模型体积在每个上述格至少为 \(X/L^{O_{A,B}(1)}\)。这解释了为何原来的小模边际结论本身不足以替代这里对近半级 \(e\) 的 BV 使用。[原分块的模型误差与 BV 支撑](../../Chen39PrimeWheelCalibration.md#真素数母集的逐类估计)

主要核为
\[
       S_x(D)=\sum_{\substack{e\le D\\P^-(e)>x}}
          \frac{\mu(e)}{\varphi(e)}\log(D/e).
\]
将 \(1/\varphi(e)\) 换为 \(1/e\)，逐项相对误差 \(O((L/\log x)/x)\)，乘上上述绝对和仍可忽略。写 \(\mu_{>x}(e)=\mu(e)1_{P^-(e)>x}\)，约定 \(e=1\) 被计入。Euler 积给
\[
\mu_{>x}=\mu*1_{\{P^+(a)\le x\}},\qquad
 S_x(D)=\sum_{\substack{a\le D\\P^+(a)\le x}}\frac1a
    \sum_{j\le D/a}\frac{\mu(j)}j\log\frac{D}{aj}
             +o_C(R^{-C}\log x).
\]
内和为 \(1+O(\exp[-c_1\sqrt{\log(D/a)}])\) 当 \(D/a\ge3\)，且一致有界。可由素数定理的经典零点自由区对 \(\sum_{j\le T}\mu(j)/j\) 部分求和得到，极限常数是 \(1/\zeta(1+s)\) 在 \(s=0\) 的一次项系数。对 \(a\le\sqrt D\) 使用该式。余下光滑数的调和和以 Rankin 指数 \(1/\log x\) 估计，至多为 \(O(e^{-\log D/(2\log x)}\log x)\)。这是因为 \(\prod_{\ell\le x}(1-\ell^{-1+1/\log x})^{-1}\ll\log x\)，比较通常 Mertens 乘积即可。全和于是等于 \(\prod_{\ell\le x}(1-1/\ell)^{-1}+O_C(R^{-C}\log x)=(e^\gamma+O_C(R^{-C}))\log x\)。

把 \(t\) 的独立粗度从 \(z\) 提至 \(y\)，只增加一条根。在 \((z,y]\)，所有外类及左低筛模都已结束，模型生存比为
\[
       \prod_{z<\ell\le y}(1-1/(\ell-1))
          =\frac{\log z}{\log y}(1+O_C(R^{-C})).
\]
它与 \(S_y(D)\) 中的 \(\log y\) 抵消，给出 (1)。原粗度下 \(t\) 的平方尾至多 \(O(X/z+\sqrt X)\) 个整数，每个 \(|W_D|+|W_{t/D}|\ll L\,2^{100(R+1)}\)。这一总费也小于原格主量的任意 \(R\) 负幂。

## 剩余的有向条件

在同一真素 \(q\)、原左低筛和两条粗伴随上，只要有固定 \(\epsilon>0\) 使
\[
       \sum_{F_y}\mu(q+6)W_{(q+6)/D}(q+6)
                    \le (e^\gamma-\epsilon)|F|\log z,               \tag{4}
\]
式 (1)–(3) 就给出 \(\gg_\epsilon |F|\log z/L\) 个实际 \(q,q+6\) 双素点。冻结这些真右点后才可按项目转移检查真陈 \(p\)。本节两条其余右式只有粗条件，完整 39ed 还需要它们满足真实伴随谓词。对已标记的四根母集，另有保留具体 \(P_2\) 权的数值下界及四素总账。[原标记母集上的定量两点条件](CalibratedSecondPrime.md)
