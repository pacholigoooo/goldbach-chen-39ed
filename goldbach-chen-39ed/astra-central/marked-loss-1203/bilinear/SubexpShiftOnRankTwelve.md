# 位移六在真实十二阶库中的单向截面

固定五行中的 A 支。使用[联合删层](../JointChiMarkedLoss.md)的 \(P_{12}\) 真实右库，\(b=w-6\) 为真陈素数。\(N_u\) 表示 \(u\) 中满足该稿条件的 \((X^{.0033},X^{.0225}]\) 短惯性标签数。令
\[
 D=G(1-N_u),\qquad P=\mathbf1_{\mathbb P}(u)\mathbf1_{\mathbb P}(w).
\]
在 \(G>0\) 时每轴至多有一个这样的标签，故逐点 \(0\le D\le1\)。若 \(D>0\)，两轴都是素数或两个不同素数的乘积。若其中有合数，至少一轴带短惯性标；因 \(N_u=0\)，此标只能在 \(w\)。因此
\[
 P=D\,\mathbf1_{\{\mu(w)=-1\}}
   =\tfrac12 D\big(1-\mu(b+6)\big).
\]
该等式也在 \(G=0\) 处成立。给定固定目标，可保留真陈左端、全积平方自由和原轮。取粗左单位作显式上费时，应取同一左低筛，或先把粗上筛截止降到已保留的左筛长以下。

唯一留下的假支是 \(w\) 短、\(u\) 无短标。原 \(P_{12}\) 误收费中的单向积分直接给
\[
 \sum(\log b)D\,\mathbf1_{\{\mu(w)=+1\}}
 \le \left[
 .002706898101941\,\log\frac{1-.0033}{1-.0225}+o(1)\right]M_n
 <(.000052653310+o(1))M_n .
\]
这给两种充分的实际单侧输入：同截面的 \(D\) 质量严格超过此上费，或其 \(\mu(b+6)D\) 和小于 \(-\delta M_n\)。第二种甚至直接给至少 \(\delta M_n\) 的双素质量。两种输入均须另证，而且 \(D\) 的非零支撑中可以没有双素。B 支为 \(b=w+6\)。此时若选 \(w\) 为移位定理的素数下标，已先要求 \(w\) 真素，且 \(\mu(w+6)=\mu(b)=-1\) 恒定。

## 上游估计能区分的集合

在提交 45a17790c，最终 Lean 声明的下标是正素数，平移是正自然数，范围 \(h\le\exp((\log x)^{1/3})\)，结论是无权和 \(o(\pi(x))\)。源码开头实际调用项目的 New.grh。高占用分支固定被命中的 \(3k\) 个素因子区间、\(k\ge1\)，再估该支上的 \(\Lambda\mu\) 和。[最终声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/45a17790c864e3b25adee658dd2cabd3e8a0f611/lean/Conjectures/Goldbach/MoebiusShiftedPrimesSubexpShift.lean#L10353) · [逐格界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/45a17790c864e3b25adee658dd2cabd3e8a0f611/lean/Conjectures/Goldbach/MoebiusShiftedPrimesSubexpShift.lean#L10056) · [项目 GRH 调用](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/45a17790c864e3b25adee658dd2cabd3e8a0f611/lean/Conjectures/Goldbach/MoebiusShiftedPrimesSubexpShift.lean#L8)


在 \(D>0\) 的实际 A 支上，\(w\) 和所有非平凡因子都由大于 \(X^{.0033}\) 的素数组成，且 \(\Omega(w)\le2\)。抽出任何除数后，余部都不能占用 \(3k\) 个区间。乘上素因子补齐这 \(3k\) 个区间也不能同时保留原素母：若乘积为 \(d>1\)，保持原线性关系的伸缩给 \(dw-6d=db\)。对由原小素数带构成的 \(d\)，有 \((d,b)=1\)，故 \(\Lambda(db)=0\)。改选与 \(6d\) 不同的平移则需要另一线性式取素的额外输入。

还有只涉及裸定理精度的检验。在全部尺度上取实际右库的上集 \(\mathcal W\)，在每个二进块仅保留四个固定仿射右式都在固定正幂以下无轮外素因子的 \(w\)。每一真实中心都属于相应块的这种上集（固定粗指数可减半以免端点问题）。四根整数上筛给 \(|\mathcal W\cap[1,2x]|\ll x/\log^4x\)，有限多个右轮不影响此界。任意两个模长至多一的函数若仅在 \(\mathcal W\) 上不同，则在整个允许的正平移范围内一致有
\[
 \left|\sum_{p\le x}\alpha_{p,h}\bigl(f(p+h)-g(p+h)\bigr)\right|
 \ll x/\log^4x,\qquad |\alpha_{p,h}|\le1 .
\]
理由是 \(p\mapsto p+h\) 在各和内单射。这个比较说明，裸和的数值误差尺度甚于真实支撑的全部质量；甚至裸和若有 \(\pi(x)/(\log x)^{1/2-\varepsilon}\) 的误差，也不能以删去一个低密度集合的办法推出该截面的符号。修改后的函数无需仍是 Möbius，因此此论证仅检验这些不等式的分辨率；它并不否定利用新乘法信息的带权定理。
