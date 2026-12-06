# 39ed 的 B 支在归一坐标中的高低分母

## 同一个实际原窗见证

取原目标 \(n\) 在 \((X+\lfloor X/2\rfloor,2X]\)，\(n\equiv16\pmod{30}\)。原右窗是 \(q\in(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]\)。B 支 \(q\equiv3\pmod5\) 写为
\[
 m=(n+4)/5,\qquad q=5u-2,\qquad v=m-u,\qquad p=5v-2.
\]
右端库存要求 \(u,5u-2,5u+4\) 均为真素，且 \(\Omega(5u+6)\le2\)。左端必须同点满足 \(v,5v-2\) 均为真素。\(p+2=5v\)、\(q+2=5u\) 保留原有两个固定因子 5。没有额外的 \(u+2\) 或 \(v+2\) 条件。原右窗在整数坐标中精确映为
\[
 u\in\left(\left\lfloor\frac{\lfloor5X/6\rfloor+2}{5}\right\rfloor,\
             \left\lfloor\frac{\lfloor7X/8\rfloor+2}{5}\right\rfloor\right].
\]
对 \(X\ge120\)，同一物理窗保证 \(u,v>5\)、\(u\le m\) 及 \(p\in(\lfloor3X/5\rfloor,2\lfloor3X/5\rfloor]\)。因此可以固定一个右序列用于整块 \(m\)。\(n\mapsto m\) 在原目标集单射，归一目标的例外数不增。[物理位置、原题双向恢复及例外映射](Chen39AffineFareyBGeometry.lean) · [原 B 支的左端代数](../goldbach-chen-39ed/fast-sol/Chen39HardUnion.lean#L77)

设 \(B\) 是此真右库存，按 \(c=m\bmod5\) 分成五个固定右序列
\[
 B_c(u)=B(u)1_{\{u\not\equiv c\pmod5\}},\qquad M_c=|\operatorname{supp}B_c|.
\]
这个删除只排除 \(v\equiv0\pmod5\)，而物理真左端 \(v>5\) 为素时本就不会出现。真正右端 \(u,5u-2>5\) 素迫使 \(u\equiv5\pmod6\)，对应 \(m\equiv4\pmod6\) 给 \(v\equiv5\pmod6\)。故在该同点库存上 \(F(v)=v(5v-2)\) 始终与 30 互素。\(B_0=B\)，其余类中也至多一类剩余质量小于 \(|B|/2\)。一个尚未覆盖的类仍可能有线性多个原目标。[同一点的小轮移除和质量比较](Chen39AffineFareyBGeometry.lean)

## 复合模的根碰撞

令 \(R_k=\{0\le v<k:k\mid F(v)\}\)。在任意交换环中，\(d=w-v\) 满足
\[
 d(5d-2)(5d+2)=(5w+2-15v)F(w)+(15w-5v-2)F(v).
\]
若 \(u+v\equiv u'+w\pmod k\) 且 \(v,w\in R_k\)，于是
\[
 k\mid (u-u')\bigl(5(u-u')-2\bigr)\bigl(5(u-u')+2\bigr).
\]
证明全程允许复合 \(k\)，包括 \(5\mid k\)。对于每个 \(a\ge0\)，在模 \(5^a\) 上的根恰为 \(0\)，因为 \(5v-2\) 是单位。若 \(k=5^ae\) 且 \((5,e)=1\)，CRT 上这个分量恰有一个选择，\(|R_k|=|R_e|\)。同样，\(5^a\) 整除上面的碰撞多项式恰等价于 \(u\equiv u'\pmod{5^a}\)。这些说法不依赖未证明的模分布。[一般复合模的根与碰差](Chen39AffineFareyRoots.lean) · [精确的五幂分量](Chen39AffineFareyFive.lean)

给定一个 \(v\) 时相容的 \(w\) 唯一，故每对 \(u,u'\) 的根碰撞个数至多 \(|R_k|\)。整数上的 \(5(u-u')=\pm2\) 都不可能，碰撞多项式只在 \(u=u'\) 时为零。因此高频平方账只付一份 \(\|B_c\|_2^2\)。平方自由条件用于左筛模数 \(d\)，以便 CRT 提升给 \(|R_d|\le\tau(d)\)，真正右端库存允许半素平方。[单一对角的完整格均方](Chen39AffineFareyAliasEnergy.lean)

## 真实高尾与低行条件

对 \(|w_d|\le1\) 且平方自由支撑的左除数权，设 \(H_D\) 为调和数，\(L=1+\log X\)。对每类 \(c\) 使用上面的实际 \(B_c\)。原目标的高分母超阈数 \(E\) 满足
\[
 E H^2\le \operatorname{SB}(N,D)\,H_D^4\left(
   H_D^2 M_c+C_\epsilon(5N+2)^\epsilon M_c^2/Y\right),
\]
其中 \(N=(2X+4)/5+O(1)\) 是归一坐标长度。物理几何已保证 \(u\le m\)，因此没有逐目标前缀截断的平方对数。若 \(D^2\le X\)，阈值 \(H=a M_c/L^k\)，则
\[
 E\ll_{\epsilon,a} XL^{2k+7}(M_c^{-1}+X^\epsilon/Y).
\]
对任何供给幂 \(\gamma>0\) 和任意低截止幂 \(\theta>0\)，只要 \(M_c\gg X^\gamma,\ Y\gg X^\theta\)，高项有幂次节省。该结论不供应 \(M_c\) 的下界。[将高尾转回原目标](Chen39AffineFareyBHigh.lean)

还可用真实差在固定右窗中的总和代替最坏除数上界。对 \(h\ne0\)，令 \(P(h)=h(5h-2)(5h+2)\)。对每个平方自由 \(k\)，模 \(k\) 上 \(P(h)\equiv0\) 至多有 \(3^{\omega(k)}\) 个根。逐素模这来自三项线性因子，模 \(5\) 仅有一个根，复合模用 CRT。换序给对 \(T\asymp X\) 的纸面估计
\[
 \sum_{1\le h\le T}\sum_{\substack{Y<k\le D\\ k\mid P(h),\ k\ \text{平方自由}}}\frac{\tau(k)}k
 \ll T(1+\log Y)^5/Y+(1+\log D)^6 .
\]
因为在平方自由 \(k\) 上 \(\tau(k)3^{\omega(k)}=6^{\omega(k)}=d_6(k)\)。\(\sum_{k\le D}d_6(k)/k\le H_D^6\)。固定前五个因子数第六个给 \(\sum_{k\le U}d_6(k)\le U H_U^5\)，用二分区间求和得到 \(d_6(k)/k^2\) 在 \(Y\) 以上的上界。每个有序差至多来自 \(M_c\) 对真实右端，负差给同一份账。因此若另外有密度级供给 \(M_c\gg X/L^b\)，在相同阈值下得到
\[
 E\ll L^{2k+b+11}+XL^{2k+b+5}(1+\log Y)^5/Y .
\]
只求 \(o(X)\) 时，\(Y=L^A\) 且 \(A>2k+b+5\) 即可，只须比较对数幂范围内的低行。这里的条件是真实库存的密度级供给。该推论不把对数节省记成幂次节省。[保留逐个真实差的已验有限式](Chen39AffineFareyAliasBound.lean) · [已形式化的三根计数与有限换序](Chen39AffineFareyCubic.lean#L123)

实际低行是
\[
\]
可将非互素于 30 的左筛模数的权置零，物理筛值精确不变。低核随后只看 \(h\le Y,(h,30)=1\)，对任何模型 \(\overline A_h(n)\) 的误差上界为
\[
 \sum_{\substack{1\le h\le Y\\(h,30)=1}}
 H_{\lfloor D/h\rfloor}^{4}\,
 |A_h(n)-\overline A_h(n)|.
\]
模型主项及误差是独立输入。普通一维或二维下筛先证明 \(F(v)\) 的粗性。要得到原 B 见证，须另有真正的左下界或转移，保留 \(v,5v-2\) 同点素性。右端 \(u,5u-2,5u+4\) 同点真素供给也仍待证明。没有把原本需要两真素的左端换成普通陈素数，或给右端附加额外平方自由条件。[低行、真左假设及原 B 见证恢复](Chen39AffineFareyB.lean)
