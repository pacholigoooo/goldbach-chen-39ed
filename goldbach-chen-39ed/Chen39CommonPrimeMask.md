# 同一份真素数子集能保留哪些相关估计

固定 $0<\alpha<1$。存在一份与尺度无关的真素数子集 $\mathcal S\subset\mathbb P$，同时满足以下两条性质。

1. 对任意一组固定的一元整系数仿射式 $f_i(t)=A_it+B_i$，设 $A_i>0$、各有理根互异，且该组局部容许。将其中所有素数测试同时换成属于 $\mathcal S$，损失是该组自然大小的 $o(1)$ 倍。下式还对一段增长模数中的每个容许余类给出了损失上界。每个固定形状可以有自己的常数和起始尺度。完全相同的式先去重。
2. 在每个充分大的原窗中，都有一整条 $n\equiv16\bmod30$ 的细进程，含 $\gg_\alpha X\exp(-C_\alpha(\log X)^\alpha)$ 个整数。进程中没有一个 $n$ 可以写成 $p+q$，其中 $p$ 是按通常整数分解定义的陈素数、$q\in\mathcal S$。即使把所有从 $\mathcal S$ 中选得到的右端全部使用，仍有这些遗漏。

性质 1 的损失上界和性质 2 都是无条件的。若对真实素数假设每个固定素数组的 Hardy–Littlewood 渐近，$\mathcal S$ 也继承各个渐近及相同主项常数。这给出了利用固定素数组观测恢复冻结题所需信息时的一条限制。原题使用全部真实素数。

## 一份共同的素数集合

取 $w(r)=\max(13,\lfloor(\log(3+r))^{\alpha/2}\rfloor)$，对每个素数 $\ell>11$ 预置 $b_\ell=\lfloor\sqrt\ell\rfloor$。保留素数 $r$，当且仅当以下至少一项成立。

- 对某枚 $11<\ell\le w(r)$ 有 $r\equiv b_\ell\bmod\ell$。
- 对至少两枚不同的 $11<\ell\le w(r)$ 有 $r\equiv b_\ell+2\bmod\ell$。

设 $L=\log X,\ H=\log L$，在 $X<t\le2X$ 数固定的 $k$ 个素数式。记 $\nu_\ell$ 为它们的零点并在模 $\ell$ 的大小，$Q_f(d)=\prod_{\ell\mid d}(\ell-\nu_\ell)$。对 $d\le D$ 平方自由且 $\log(3+\log D)=o(H)$，在每个容许的 $t\equiv a\bmod d$ 内，至少一枚 $f_i(t)$ 从真素数组中被删去的点数一致地至多为
$$
 C_f\,\frac{X}{L^k Q_f(d)}\,
 \frac{1+\log\tau}{\tau^2},
 \qquad \tau=\frac{\log w(\lfloor c_f X\rfloor)}{\log(3+\log D)}\longrightarrow\infty .
$$
其中 $c_f>0$ 足够小，使所有 $f_i(t)\ge c_fX$。对 $D=L^A$、$A$ 固定，额外损失为自然尺度的 $O_{f,A,\alpha}((\log H)^3/H^2)$。

固定被删的下标 $i$。在充分大的 $\ell$ 上，各斜率可逆，原式给 $k$ 个相异禁根，另两条 $f_i(t)\equiv b_\ell,b_\ell+2$ 各占一个不同的容许类。为核对与第 $j$ 个禁根的碰撞，写 $f_i(-B_j/A_j)=u/v$ 为固定有理数。对 $e=0,2$ 均有 $0<|v(b_\ell+e)-u|<\ell$ 最终成立。这一步也覆盖形状中含五倍斜率的真素余因子。

令 $S$ 为常数截断以上、$\ell\le w(\lfloor c_fX\rfloor)$ 且 $\ell\nmid d$ 的标记素数。被删掉时第一额外类零命中，第二额外类至多命中一次。相容细余类的比例至多为
$$
 \prod_{\ell\in S}\left(1-\frac{2}{\ell-k}\right)
 \left(1+\sum_{\ell\in S}\frac1{\ell-k-2}\right)
 \ll_f (1+\log\tau)/\tau^2 .
$$
最后一步用 $\sum_{\ell\in S}1/(\ell-k)\ge\log\tau-O_f(1)$。整步长 $d\prod_{\ell\in S}\ell=X^{o(1)}$，在每个细类施行固定维数 $k$ 的整数上筛，得到 $O_f(X/[L^k Q_f(d)\prod_{\ell\in S}(\ell-k)])$。可取固定小幂筛限，使分块上权的模数支撑至多为 $X^{1/4}$；逐模区间端点误差按 $\sum_{e\le X^{1/4}} k^{\omega(e)}$ 汇总，足以吸收。对 $k$ 个被删下标取并即得结论。[相同计数的四根情形](Chen39WheelPrecision.md#逐余类误差趋零仍可漏掉多少目标)

## 清空整条原目标进程

令 $U=w(2X)$。用中国剩余定理指定 $n\equiv16\bmod30$ 和所有 $11<\ell\le U$ 的 $n\equiv b_\ell\bmod\ell$。若 $q\in\mathcal S,\ p=n-q$ 为真陈素数，第一种保留条件迫使 $p=\ell$。第二种迫使 $p+2=\ell_1\ell_2$，因为两枚不同素数已经用完伴随所容许的全部重数。两种情形均有 $p\le U^2$，这里包括所有 $q\le n$。

对每个素数 $p\le U^2$，从 $(2U^2,4U^2]$ 各选一枚不同的素数 $s_p$。素数定理保证数目足够，各 $s_p$ 也与原轮模互素。再指定 $n\equiv p\bmod s_p$。此时 $q=n-p>s_p$ 且 $s_p\mid q$，和 $q$ 素矛盾。合并后步长的对数为 $O(U+\pi(U^2)\log U)=O_\alpha(L^\alpha)$，从原窗的长度得到宣称的目标数。先固定了 $\mathcal S$，各尺度只选择待检验的目标进程。[真实陈左端与额外进程的 Lean 引理](Chen39WheelPrecision.lean#L143) · [固定平移的独立推导](fast-sol/Chen39FixedShiftHLSubstock.md)
