# 39ed 冻结声明与公开复核记录

本次审计以北京时间 2026 年 12 月 2 日零点后的只读查询为准。官网 `statement` 与保存的 `desk39.statement` 相同，文件末尾换行除外。官网返回 `proved=false`、`pending_verifications=0`、`takes_cuts=false`。保存文件的 SHA-256 为 `F592824532AB34363467B5E984306285E08CD05464161A2D519146F61CF84675`。[官网任务记录](https://www.goldbach.tech/api/task?lemma=L-goldbach-cut-39ed11f55ca954f1bb1e72b3)

## PR #7246 上的实际提交

PR 于 2026-12-01 14:32:37 UTC 开启，查询时仍开放。它含一个提交 `1844ae0a7b0d401cd4b19cebba6abf01324db020`，提交时间为 14:29:41 UTC，API 返回的 base 为 `595d7f5cf833664c7409216448cb086ade6e5e0d`。作者分支在 `pacholigoooo/goldbach-proofs`。公开提交新增的三份文件均在 `research/notes/`，合计 1503 行。[PR](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7246) · [提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/1844ae0a7b0d401cd4b19cebba6abf01324db020)

本地人工复核工作树的 HEAD 是 `46277a6c7ab204af4d5974a17ed8ed36a9be8c46`。对三个本地文件运行 `git hash-object --no-filters` 的结果逐一匹配公开 head 的 Git blob。再将本地字节编码为 Base64，与 GitHub Contents API 的原始 Base64 逐一比对，三个文件的字节均相同。两份公开 Lean 源码在本地独立重编，使用 Lean 4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，开启 `autoImplicit=false` 和 `warningAsError=true`，均退出 0。

| 公开文件 | Git blob |
|---|---|
| [ChenHitsLogarithmic.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1844ae0a7b0d401cd4b19cebba6abf01324db020/research/notes/ChenHitsLogarithmic.lean) | `5edb636b0df7b4fc0b1c3cb2e2da02c5edac2755` |
| [ChenRightWindowReduction.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1844ae0a7b0d401cd4b19cebba6abf01324db020/research/notes/ChenRightWindowReduction.lean) | `c3a140c45cc38322242b2b231b93ab4f0edd075d` |
| [chen-right-window-review.md](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1844ae0a7b0d401cd4b19cebba6abf01324db020/research/notes/chen-right-window-review.md) | `68ac641cc3d7535f51485a939282108596173cc7` |


## 已编译的类型与推导方向

令 $A_X$ 为右窗 $[X+\lfloor X/2\rfloor+1,2X]$ 中模 6 余 4 的自然数，$R(n)$ 为满足原题三个陈素数条件的不同 $p$ 的个数，$E_X=\{n\in A_X:R(n)=0\}$。原题要求 $|E_X|\ll X^{1-\delta}$，其中同一组常数对所有充分大的整数 $X$ 生效。独立编译的 `Audit7246.lean` 以 `Iff.rfl` 验证 `FrozenClaim` 与官网冻结式定义等同。`frozen_statement_of_inverse_moment` 的类型就是 `InverseMomentEstimate → Desk39Spec`。其前提包含独立的量化估计。[Lean 审计](Audit7246.lean) · [公开条件定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1844ae0a7b0d401cd4b19cebba6abf01324db020/research/notes/ChenRightWindowReduction.lean#L476)

- `right_window_five_hits_log` 无额外假设地给出 $\gg X/(1+\log(3X+1))^4$ 个真实成功，见证可取 $q=5$、$q+6=11$。`right_window_hits_log` 对全部真实成功给出同量级下界。Lean 核对 `RightWindowHits X` 恰为 $A_X\setminus E_X$。由窗口计数 $|A_X|=X/12+O(1)$，原题会给出 $|A_X\setminus E_X|=X/12+O(X^{1-\delta})$。公开的对数下界仍容许 $|E_X|$ 为线性量级。[公开下界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1844ae0a7b0d401cd4b19cebba6abf01324db020/research/notes/ChenHitsLogarithmic.lean#L961)
- `simultaneous_matching k` 无额外假设地控制 $D_{X,k}$，其中 $D_{X,k}$ 是至少缺少一个指定模数匹配的候选目标集合。对每个固定 $k$，最终 $|D_{X,k}|\le X^{1-\gamma_k}$。模数满足 $7\le d\le(\log X)^k$ 且与 30 互素。真实共享表示对所有模数都给出匹配，故 Lean 核对 $D_{X,k}\subseteq E_X$，原题甚至给出同一常数和指数的全 $k$ 上界。`Matched d n` 在 $d>n+6$ 时与真实共享表示等价。公开的模数范围至多为固定次对数幂，见证可以随 $d$ 变化。[同余定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1844ae0a7b0d401cd4b19cebba6abf01324db020/research/notes/ChenRightWindowReduction.lean#L355)
- 令 $S_X=A_X\setminus D_{X,1}$。Lean 核对了不交分解 $E_X=D_{X,1}\sqcup(E_X\cap S_X)$，由已证同余界得到完整等价。冻结题当且仅当 $|E_X\cap S_X|$ 有幂次节省。这是只数 $R=0$ 的条件，仍待证明。[Lean 中的等价](Audit7246.lean)
- 公开的倒数矩还满足精确恒等式 $\sum_{n\in S_X}(1+R(n))^{-1}=|E_X\cap S_X|+\sum_{n\in S_X,\ R(n)>0}(1+R(n))^{-1}$。Lean 核对该倒数矩有幂次节省，当且仅当冻结题成立且右边第二项也有幂次节省。因而它是充分输入，并额外要求控制成功目标。更具体地，若倒数矩为 $O(X^{1-\eta})$，任取 $0<\beta<\eta$，其中 $R(n)\le X^\beta$ 的目标数为 $O(X^{1-\eta+\beta})$，因为这些目标各贡献至少 $(1+X^\beta)^{-1}$。[公开估计定义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1844ae0a7b0d401cd4b19cebba6abf01324db020/research/notes/ChenRightWindowReduction.lean#L418) · [Lean 中的倒数矩分解](Audit7246.lean)
- 本地重编的 `GapSixNecessary.lean` 从同一冻结式推出任意大的 $q\equiv5\pmod6$ 使 $q,q+6$ 都是陈素数。若 $Q(Y)$ 数到 $Y$ 为止的这类 $q$，还推出充分大的整数 $M$ 满足 $Q(24M)+1\ge\log(24M)/(96(1+\log4))$。审计用 `Iff.rfl` 对齐这两条本地必要性定理的前提。[本地必要性证明](../GapSixNecessary.lean) · [Lean 冻结式对齐](Audit7246.lean)

公开的两条成功下界、同余定理、条件定理、本地两条端点必要性定理及上面的两个等价均经 `#print axioms` 核对，只依赖 `propext`、`Classical.choice`、`Quot.sound`。

## #6952 与 #6962 的历史反馈

PR #6952 于 2026-11-30 14:38:18 UTC 开启，申请人工复核 OC-0105 的有限层归约，PR 正文将三个解析估计列为前提。两个原始提交为 `2ac5378ac8ff8017385bb31d19f2a31da3ddda87`（14:36:13 UTC）和 `8f628179da1a200fdb0d68b27936fc0fb851ce53`（14:53:39 UTC）。NanachiKyubey 于 15:31:43 UTC 合并，合并 SHA 为 `0e07bdd815e10450a2eb741445992720732704d3`，其提交时间为 15:31:42 UTC。该提交只新增 `research/notes/` 中的一份 Lean 文件及一份说明。[PR 与合并事件](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6952) · [首提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/2ac5378ac8ff8017385bb31d19f2a31da3ddda87) · [最终 head](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/8f628179da1a200fdb0d68b27936fc0fb851ce53) · [合并提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0e07bdd815e10450a2eb741445992720732704d3)

PR 讨论只有 Codex 机器摘要，机器审查于 14:57:14.705120 UTC 在 `8f628179…` 完成，结果为零 findings，GitHub review submissions 和行内 review comments 均为空。最终 head 恰有一个 Check Run，`no-legacy-namespace` 于 15:06:38 至 15:06:57 UTC 成功。合并 SHA 的 Check Runs API 列出两项，`no-legacy-namespace` 于 15:31:50 至 15:32:15 UTC 成功，`Goldbach CI / catalogue release` 于 15:36:12 UTC 记录失败，GitHub App 的输出指向 Jenkins `goldbach-isolated-catalogue` #880。这两个 SHA 的 Check Runs 中均无 `Goldbach CI / formal Lean verdict`。公开可核实的维护者动作是合并研究笔记，目录检查记录针对发布步骤。[机器评论](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6952#issuecomment-7281697589) · [head 检查](https://github.com/CGandGameEngineLearner/goldbach-proofs/actions/runs/46444083156/job/141945094871) · [合并 SHA 命名检查](https://github.com/CGandGameEngineLearner/goldbach-proofs/actions/runs/46451359505/job/141962462445) · [合并 SHA 目录检查](https://github.com/CGandGameEngineLearner/goldbach-proofs/runs/141965462404)

#6962 是仍开放的目录发布 issue，由 wenshaojiew418 于 2026-11-30 15:04:09 UTC 创建。正文与其 15:06:36 UTC 的补充报告指向较早的 `79306879f3475bbd0b984b1d96b944b4eb342a72`。PAGITYNEMO 的评论由 GitHub 记录为 15:42:05 UTC，正文另标注取样时间为 15:47 UTC。评论报告了 #6952 合并 SHA 的 #880 失败，并指出 `0e07bdd…` 未触及目录文件，在发布扫描中跳过。Check Runs API 独立确认 #880，合并提交的文件列表也支持该 SHA 未改目录文件。WeiKun 于 2026-12-01 08:33:27 UTC 补充另有任务受目录发布延迟影响。这里涉及目录发布时间，未出现针对 #6952 或 #7246 数学内容的人工结论。[issue](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/6962) · [最初补充](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/6962#issuecomment-7282444891) · [指出 #880 的评论](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/6962#issuecomment-7283433695) · [后续反馈](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/6962#issuecomment-7305475187)

## 复现

下面的 PowerShell 命令复用工作区现有的已锁定 Lean 工程和依赖缓存。若 `lake` 不在 `PATH`，将 `$lake` 设为 Lean 4.36.0 安装目录中 `lake.exe` 的完整路径。

```powershell
$notes = "$workspace/goldbach-39ed-manual-review/research/notes"
$work = "$workspace/goldbach-chen-39ed"
$audit = "$work/normal-sol"
$out = "$audit/.audit7246-build"
$lake = 'lake'

Set-Location "$workspace/goldbach-two-sol-1130/lean"
& $lake env lean --version
git -C .lake/packages/mathlib rev-parse HEAD
$null = New-Item -ItemType Directory -Force -Path $out
foreach ($name in @('ChenHitsLogarithmic', 'ChenRightWindowReduction')) {
    git hash-object --no-filters "$notes/$name.lean"
    & $lake env lean '-DautoImplicit=false' '-DwarningAsError=true' "--root=$notes" `
        -o "$out/$name.olean" "$notes/$name.lean"
    if ($LASTEXITCODE -ne 0) { throw "Lean failed for $name" }
}
git hash-object --no-filters "$notes/chen-right-window-review.md"
& $lake env lean '-DautoImplicit=false' '-DwarningAsError=true' "--root=$work" `
    -o "$out/GapSixNecessary.olean" "$work/GapSixNecessary.lean"
if ($LASTEXITCODE -ne 0) { throw 'Lean failed for GapSixNecessary' }

$pwsh = (Get-Command pwsh).Source
$leanPrefix = & $lake env lean --print-prefix
if ($LASTEXITCODE -ne 0) { throw 'Lean toolchain location is unavailable' }
$projectLean = Join-Path $leanPrefix 'bin/lean.exe'
if (-not (Test-Path -LiteralPath $projectLean)) { throw 'Lean executable is unavailable' }
$projectLeanPath = & $lake env $pwsh -NoProfile -Command '$env:LEAN_PATH'
if ($LASTEXITCODE -ne 0) { throw 'Lean project import path is unavailable' }
$previousLeanPath = $env:LEAN_PATH
try {
    $env:LEAN_PATH = $out + [IO.Path]::PathSeparator + $projectLeanPath
    & $projectLean '-DautoImplicit=false' '-DwarningAsError=true' "--root=$audit" "$audit/Audit7246.lean"
    if ($LASTEXITCODE -ne 0) { throw 'Lean failed for Audit7246' }
} finally {
    $env:LEAN_PATH = $previousLeanPath
}
```

公开 GitHub 记录可以通过 REST 重查。`issues/{n}/comments` 是 PR 讨论区评论，`pulls/{n}/comments` 是行内评注，`pulls/{n}/reviews` 是已提交 review，`statuses` 和 `check-runs` 分属两套检查接口。将下面的结果按上文的确切 SHA 与时间对照。

```powershell
$desk = Invoke-RestMethod 'https://www.goldbach.tech/api/task?lemma=L-goldbach-cut-39ed11f55ca954f1bb1e72b3'
$desk | Select-Object proved,pending_verifications,takes_cuts,cut_reason
$saved = (Get-Content -Raw -LiteralPath 'tools/audit39public/desk39.statement').Trim()
if ($desk.statement -cne $saved) { throw 'The saved 39ed statement differs from the task API' }

$api = 'https://api.github.com/repos/CGandGameEngineLearner/goldbach-proofs'
$headers = @{ 'User-Agent' = 'Goldbach-ReadOnly-Audit'; Accept = 'application/vnd.github+json' }
$head = '1844ae0a7b0d401cd4b19cebba6abf01324db020'
$notes = 'goldbach-39ed-manual-review/research/notes'
foreach ($name in 'ChenHitsLogarithmic.lean', 'ChenRightWindowReduction.lean', 'chen-right-window-review.md') {
    $remote = Invoke-RestMethod -Headers $headers -Uri "$api/contents/research/notes/${name}?ref=$head"
    $encoded = [Convert]::ToBase64String([IO.File]::ReadAllBytes("$notes/$name"))
    if ($encoded -cne ($remote.content -replace '\s','')) { throw "Public bytes differ for $name" }
}
foreach ($n in 7246, 6952) {
    foreach ($path in "pulls/$n", "pulls/$n/commits", "issues/$n/comments", "pulls/$n/comments", "pulls/$n/reviews") {
        Invoke-RestMethod -Headers $headers -Uri "$api/$path"
    }
}
Invoke-RestMethod -Headers $headers -Uri "$api/issues/6962/comments"
foreach ($sha in @('1844ae0a7b0d401cd4b19cebba6abf01324db020',
    '8f628179da1a200fdb0d68b27936fc0fb851ce53', '0e07bdd815e10450a2eb741445992720732704d3')) {
    Invoke-RestMethod -Headers $headers -Uri "$api/commits/$sha/check-runs"
    Invoke-RestMethod -Headers $headers -Uri "$api/commits/$sha/statuses"
}
```
