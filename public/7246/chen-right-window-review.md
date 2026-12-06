# 右半区间中共享陈素数的两个目标

申请人工复核的任务为 `L-goldbach-cut-39ed11f55ca954f1bb1e72b3`。对自然数 $X$，取 $W_X=(X+\lfloor X/2\rfloor,2X]\cap\mathbb N$。称素数 $p$ 为陈素数，如果 $p+2$ 的素因子总数至多为二，重数计入。原题要求存在 $0<\delta<1$ 和 $C>0$，使每个充分大的 $X$ 对应的右窗 $W_X$ 中，模六余四且缺少表示的目标至多有 $CX^{1-\delta}$ 个。这里的表示要求 $n=p+q$，且 $p,q,q+6$ 均为陈素数。两次表示 $n=p+q$ 和 $n+6=p+(q+6)$ 共用同一个 $p$。[研究台冻结题面](https://www.goldbach.tech/api/task?lemma=L-goldbach-cut-39ed11f55ca954f1bb1e72b3)

## 真实表示的数量

存在 $a>0$，对每个充分大的 $X$，上述目标中至少有

$$
\frac{aX}{(1+\log(3X+1))^4}
$$

个不同的 $n$ 具有所需表示。它们都可取 $q=5$，因为 $5,7,11,13$ 均为素数。证明从项目已有的加权陈筛估计出发，在 $(3X,7X/2]$ 中选取一个二次目标 $6t^2+4$。表示的两个加数都在 $(X,2X]$，至少一个超过 $3X/2$。固定目标后，一个加数决定另一个。四个局部剩余类给出对数的四次方，有限个小素数的损失并入常数。最后将右窗里的陈素数加五，右端至多损失五个目标。对应声明为 `GoldbachChenRightWindow.right_window_five_hits_log` 和 `right_window_hits_log`。[证明文件](./ChenHitsLogarithmic.lean) · [所用的陈筛输入](https://github.com/pacholigoooo/goldbach-proofs/blob/1844ae0a7b0d401cd4b19cebba6abf01324db020/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean)

## 同余匹配与一个待证估计

对每个固定的整数 $k\ge0$，存在 $0<\gamma_k<1$。对充分大的 $X$，从候选目标中删去至多 $X^{1-\gamma_k}$ 个，其余每个 $n$ 对所有 $7\le d\le(\log X)^k$、$\gcd(d,30)=1$ 的整数 $d$ 均有四个陈素数满足

$$
n=p+q,\qquad n+6=r+s,\qquad p\equiv r\pmod d.
$$

例外集同时适用于所有这些模数，四个素数可以随 $d$ 改变。证明用中国剩余定理选相容的剩余类，再对项目已有的指定等差数列估计取并集。对应声明为 `ChenResidueTransfer.simultaneous_matching`。[证明文件](./ChenRightWindowReduction.lean) · [所用的等差数列定理](https://github.com/pacholigoooo/goldbach-proofs/blob/1844ae0a7b0d401cd4b19cebba6abf01324db020/lean/Conjectures/Goldbach/ChenPrescribedProgressions.lean)

取 $k=1$，令 $S_X$ 为对该范围内所有 $d$ 均有匹配的候选目标。令 $R(n)$ 为给出真实表示的不同第一加数 $p$ 的个数。若存在 $\eta,C>0$，使充分大的 $X$ 都有

$$
\sum_{n\in S_X}\frac{1}{1+R(n)}\le C X^{1-\eta},
$$

则原题成立，指数可取 $\min(\gamma_1,\eta)$。在 $S_X$ 外，同余匹配定理控制例外数。在 $S_X$ 内，每个失败目标的 $R(n)$ 都是零，在和中贡献一。Lean 声明 `ChenCorrelationReduction.frozen_statement_of_inverse_moment` 的参数 `InverseMomentEstimate` 就是上式。这个估计仍待证明。同余允许 $p$ 和 $r$ 取不同的值，成功目标数的下界也容许剩余目标仍有线性数量。[条件定理及其假设](./ChenRightWindowReduction.lean)

## 复核方法

在项目的 Lean 4.36.0 环境中运行以下命令。两个笔记文件各自只依赖上游模块，可以独立检查。

```sh
cd lean
lake build Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d Conjectures.Goldbach.ChenPrescribedProgressions
lake env lean ../research/notes/ChenHitsLogarithmic.lean
lake env lean ../research/notes/ChenRightWindowReduction.lean
```

贡献账号为 `pacholigoooo`。形式化工作使用了 OpenAI Codex 和 OpenAI 的 GPT-6.2 Sol。陈筛权的构造沿用了项目已发表的 `ChenSquareSample.ChenMinor.block_saving`，文件头保留了来源和版本。
