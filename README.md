# ReasBook

**English** | [简体中文](README.zh-CN.md)

Reading and review website: [https://reasbook.reaslab.io](https://reasbook.reaslab.io/)

[Static Docs and Verso](https://optpku.github.io/ReasBook/) ·
[Read and review](https://reasbook.reaslab.io/review/)

**ReasBook** is a Lean 4 project for formalizing mathematics from textbooks
and research papers. It preserves the structure of the original references
while producing machine-checkable statements and proofs. Use the Docs, Verso,
and available theorem-map links in the Books and Papers tables below to
explore each formalization.

Try [Quokka](https://quokka.reaslab.io/), our online system for automatically
formalizing mathematical textbooks and research papers into Lean 4 projects.

## Online reading and review

[ReasBook Reviewer](https://reasbook.reaslab.io/) is our online platform for
reading and reviewing the formalized textbooks and papers in this repository.
[Open the reviewer](https://reasbook.reaslab.io/review/) to choose a book or
paper and inspect its definitions, theorems, and proofs.

- Read Lean source alongside available Docs and Verso pages.
- Explore theorem dependency graphs to inspect relationships between statements
  and proofs.
- Post review comments on individual declarations after signing in with ReasLab;
  reading does not require an account.

Available documentation and graph evidence vary by project and declaration.
[Static Docs and Verso](https://optpku.github.io/ReasBook/) are also available
as a separate entry point. For self-hosting, see
[Run the reading and review platform](#run-the-reading-and-review-platform).

## Toolchain Branches

| Branch | Lean/mathlib | Registry status | Books/Papers |
| --- | --- | --- | ---: |
| `v4.32.0` | `v4.32.0` | Active | 1 / 4 |
| `v4.32.2` | `v4.32.2` | Active | 0 / 2 |
| `v4.30.0` | `v4.30.0` | Active | 9 / 2 |
| `v4.26.0` | `v4.26.0` | Active | 4 / 2 |
| `v4.29.0` | `v4.29.0` | Historical, outside the active registry | 1 / 0 |

`main` is the cross-version catalog. Source code stays on the registered
version branches; the lightweight link folders below make each entry
discoverable from this branch. The historical `v4.29.0` Klenke source is retained separately and is not included in the published site.

Registry status: `Empty` (not included in active releases) · `Active`
(accepting PRs and included in release planning) · `Frozen` (kept, no new
books) · `Archived` (historical only). Counts describe source directories and
therefore may be nonzero on an `Empty` branch.

## Main-branch Link Folders

Each directory in these indexes is a landing page for one book or paper. Open a
directory and follow its prominent source link to the exact version branch and
project folder.

- [Books](https://github.com/optpku/ReasBook/tree/main/ReasBook/Books/)
- [Papers](https://github.com/optpku/ReasBook/tree/main/ReasBook/Papers/)

## Architecture

ReasBook separates versioned mathematical sources from cross-version tooling
and generated output:

| Path | Responsibility |
| --- | --- |
| `ReasBook/` | Lean sources on their matching version branches |
| `ReasBookWeb/` | Verso site shell and catalog generation |
| `apps/reasbook-reviewer/` | Public reading, source/docs/graph inspection and authenticated review comments |
| `sdk/` | Reusable build, Verso, theorem-graph, comparator, and deployment APIs |
| `scripts/` | Thin repository-specific build and Pages adapters |
| `config/` | Toolchain registry, canonical versions, release profiles, and schemas |

Generated sites, Lake artifacts, logs, and release state live outside the
checkout under the configured cache root. Git history contains source and
configuration, not generated sites. The immutable release and rollback model
is recorded in [ADR-0001](docs/decisions/0001-static-release-pipeline.md).

## Quick Start

Use the Books and Papers tables below to choose a formalization. Each entry records its exact version branch,
source directory, and available documentation. Follow the matching branch link
when you need to inspect or check the Lean source.

### Download One Book with Git

Lean sources live on version branches. First find the book in the table below
and note the version branch and directory shown by its source link. Git 2.25 or
newer can use a sparse checkout to download that book without fetching the
contents of every other book. For example, these commands download **Analysis
II** from `v4.30.0`:

```bash
git clone --filter=blob:none --sparse --depth 1 --branch v4.30.0 --single-branch https://github.com/optpku/ReasBook.git ReasBook-Analysis2
cd ReasBook-Analysis2
git sparse-checkout set ReasBook/Books/Analysis2_Tao_2022
git branch --show-current
git sparse-checkout list
```

The final two commands should report `v4.30.0` and
`ReasBook/Books/Analysis2_Tao_2022`. To receive later commits on that version
branch, run `git pull --ff-only` from the clone. For another title, replace the
branch and directory with the exact values from its source link; paths are
case-sensitive. The same procedure works for a paper by using its
`ReasBook/Papers/<directory>` path.

For local development, documentation generation, comparison, and static-site
deployment, use the focused SDK guide for the relevant capability:

| Capability | Guide |
| --- | --- |
| Lean build and reachable project documentation | [Build SDK](sdk/build/README.md) |
| Verso site and literate pages | [Verso SDK](sdk/verso/README.md) · [upstream Verso](https://github.com/leanprover/verso) |
| Theorem dependency maps | [Theorem graph SDK](sdk/theorem_graph/README.md) |
| Challenge/Solution comparison | [Comparator SDK](sdk/comparator/README.md) · [upstream Comparator](https://github.com/leanprover/comparator) |
| Multi-stage deployment and release assembly | [Deploy SDK](sdk/deploy/README.md) |

See the relevant SDK guide for operational commands. This README is the
public catalog; use each project's Docs, Verso, or available theorem-map link.

## Run the reading and review platform

[ReasBook Reviewer](apps/reasbook-reviewer/README.md) is part of this repository.
It serves books and papers from the existing SDK cache and supports signed-in
review comments. From the repository root, with Python 3.11+:

```bash
python3.11 -m venv apps/reasbook-reviewer/.venv
apps/reasbook-reviewer/.venv/bin/python -m pip install -r apps/reasbook-reviewer/requirements.txt
export REASBOOK_CACHE_ROOT=/srv/reasbook-cache
apps/reasbook-reviewer/start_server.sh
```

Point `REASBOOK_CACHE_ROOT` at the cache you already built; no Lean compilation
runs at server startup. Open <http://127.0.0.1:8876/ReasBook/>. An empty cache
shows pending indexes; sign-in is optional for reading and required for posting.
The [deployment guide](apps/reasbook-reviewer/README.md#container-deployment)
covers Docker Compose, persistent comment storage and ReasLab authentication.
GitHub Pages remains the static publication target; public comments require the
reviewer backend.

## Sponsors

- Beijing International Center for Mathematical Research, Peking University
- Great Bay University
- Huawei
- iQuest Research
- Sino-Russian Mathematics Center
- National Natural Science Foundation of China

## Books

Titles open their catalog pages; version links open the Lean source directly.

| Formalization | Source | Contributors | Resources |
| --- | :---: | --- | --- |
| **[A Concise Course in Algebraic Topology](ReasBook/Books/AlgebraicTopology_May_1999/)**<br><sub>J. Peter May (1999)</sub> | [`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Books/AlgebraicTopology_May_1999/) | Ze Yuan, Zichen Wang, Zaiwen Wen | [Docs](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/AlgebraicTopology_May_1999/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/books/algebraictopology_may_1999/) &#124; [Theorem map](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/books/algebraictopology_may_1999/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/algebraictopology_may_1999/) |
| **[Analysis II](ReasBook/Books/Analysis2_Tao_2022/)**<br><sub>Terence Tao (4th ed., 2022)</sub> | [`v4.26.0`](https://github.com/optpku/ReasBook/tree/v4.26.0/ReasBook/Books/Analysis2_Tao_2022/)<br>[`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Books/Analysis2_Tao_2022/) | <details><summary>9 contributors</summary><sub>Chenyi Li, Min Cui, Qiming Dai, Shu Miao, Wanli Ma, Yi Yuan, Zichen Wang, Ziyu Wang, Zaiwen Wen</sub></details> | [Docs](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/Analysis2_Tao_2022/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/books/analysis2_tao_2022/) &#124; [Theorem map](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/books/analysis2_tao_2022/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/analysis2_tao_2022/) |
| **[Combinatorial Group Theory](ReasBook/Books/CombinatorialGroupTheory_Magnus_2004/)**<br><sub>Lyndon and Schupp (1977)</sub> | [`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Books/CombinatorialGroupTheory_Magnus_2004/) | Zichen Wang, Zaiwen Wen | [Docs](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/CombinatorialGroupTheory_Magnus_2004/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/books/combinatorialgrouptheory_magnus_2004/) &#124; [Theorem map](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/books/combinatorialgrouptheory_magnus_2004/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/combinatorialgrouptheory_magnus_2004/) |
| **[Convex Analysis](ReasBook/Books/ConvexAnalysis_Rockafellar_1970/)**<br><sub>R. Tyrrell Rockafellar (1970)</sub> | [`v4.26.0`](https://github.com/optpku/ReasBook/tree/v4.26.0/ReasBook/Books/ConvexAnalysis_Rockafellar_1970/) | <details><summary>22 contributors</summary><sub>Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, Zaiwen Wen, xdedlhqhw</sub></details> | [Docs](https://optpku.github.io/ReasBook/versions/v4.26.0/docs/ReasBook/Books/ConvexAnalysis_Rockafellar_1970/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.26.0/books/convexanalysis_rockafellar_1970/) &#124; [Theorem map](https://optpku.github.io/ReasBook/versions/v4.26.0/theorem-maps/books/convexanalysis_rockafellar_1970/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/convexanalysis_rockafellar_1970/) |
| **[Convex Analysis and Monotone Operator Theory in Hilbert Spaces](ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/)**<br><sub>Bauschke and Combettes (2nd ed., 2017)</sub> | [`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/) | Yifan Bai, Zichen Wang, Zaiwen Wen | [Docs](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/books/convexanalysismonotoneoperators_bauschkecombettes_2017/) &#124; [Theorem map](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/books/convexanalysismonotoneoperators_bauschkecombettes_2017/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/convexanalysismonotoneoperators_bauschkecombettes_2017/) |
| **[First-Order Methods in Optimization](ReasBook/Books/FirstOrderMethodsOptimization_Beck_2017/)**<br><sub>Amir Beck (2017)</sub> | [`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Books/FirstOrderMethodsOptimization_Beck_2017/) | <details><summary>9 contributors</summary><sub>Shu Miao, Zichen Wang, Zaiwen Wen, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma</sub></details> | [Docs](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/FirstOrderMethodsOptimization_Beck_2017/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/books/firstordermethodsoptimization_beck_2017/) &#124; [Theorem map](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/books/firstordermethodsoptimization_beck_2017/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/firstordermethodsoptimization_beck_2017/) |
| **[Integer Programming](ReasBook/Books/IntegerProgramming_Conforti_2014/)**<br><sub>Conforti, Cornuejols, and Zambelli (2014)</sub> | [`v4.26.0`](https://github.com/optpku/ReasBook/tree/v4.26.0/ReasBook/Books/IntegerProgramming_Conforti_2014/)<br>[v4.30.0 candidate](https://github.com/TropicalFatFish/ReasBook-integer-programming/tree/book/integer-programming-v4.30.0/ReasBook/Books/IntegerProgramming_Conforti_2014/) | <details><summary>38 contributors</summary><sub>Binghe Huang, Chenglin Li, Chenrui Yang, Chenxi Liu, Congyuan Lei, Dongye Song, Fuzhi Wang, Haodong Zhang, Jiangnan Song, Jinmin Song, Junze Qiao, Junzhe Lai, Kaiwen He, Liming Han, Lurong Yang, Meng Zhou, Pengqi Lei, Renran Luo, Siyan Chen, Wangqi Liu, Wenxin Zeng, Wanli Ma, Wenxuan Wu, Xinru Zhu, Xu Han, Xutianshi Tao, Yichao Guo, Youyou Qin, Yuhan Zhang, Yushen Guo, Yutong Zhang, Ze Zhai, Zheng Ma, Zhiyong Chen, Zichen Wang, Zichen Xu, Zihao Liu, Zaiwen Wen</sub></details> | [Docs](https://optpku.github.io/ReasBook/versions/v4.26.0/docs/ReasBook/Books/IntegerProgramming_Conforti_2014/Book.html) &#124; v4.26.0: project skeleton; no statements or Verso reading pages yet<br><sub>v4.30.0 candidate: source submitted in [PR #123](https://github.com/optpku/ReasBook/pull/123); root compilation and 3 axiom outputs pending; formalization contributors: Ziyu Wang, Zaiwen Wen; DPRM upstream: Cameron Freer</sub> |
| **[Introduction to Real Analysis, Volume I](ReasBook/Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/)**<br><sub>Jiri Lebl (v6.2, 2025)</sub> | [`v4.26.0`](https://github.com/optpku/ReasBook/tree/v4.26.0/ReasBook/Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/)<br>[`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/) | Zichen Wang, Zaiwen Wen | [Docs](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/books/introductiontorealanalysisvolumei_jirilebl_2025/) &#124; [Theorem map](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/books/introductiontorealanalysisvolumei_jirilebl_2025/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/introductiontorealanalysisvolumei_jirilebl_2025/) |
| **[Lectures on Convex Optimization](ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/)**<br><sub>Yurii Nesterov (2nd ed., 2018)</sub> | [`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/) | Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long | [Docs](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/books/introductorylecturesonconvexoptimization_nesterov_2004/) &#124; [Theorem map](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/books/introductorylecturesonconvexoptimization_nesterov_2004/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/introductorylecturesonconvexoptimization_nesterov_2004/) |
| **[Optimization Theory and Methods: Nonlinear Programming](ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/)**<br><sub>Wenyu Sun and Ya-xiang Yuan (2006)</sub> | [`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/) | Chenyi Li, Wanli Ma, Zichen Wang | [Docs](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/OptimizationTheoryAndMethods_SunYuan_2006/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/books/optimizationtheoryandmethods_sunyuan_2006/) &#124; [Theorem map](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/books/optimizationtheoryandmethods_sunyuan_2006/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/optimizationtheoryandmethods_sunyuan_2006/) |
| **[Probability Theory: A Comprehensive Course](ReasBook/Books/ProbabilityTheory_Klenke_2020/)**<br><sub>Achim Klenke (3rd ed., 2020)</sub> | [`v4.29.0`](https://github.com/optpku/ReasBook/tree/v4.29.0/ReasBook/Books/ProbabilityTheory_Klenke_2020/) | Xuanzhi Ren, Zichen Wang | Source only (excluded from the current release profile) |
| **[Lectures on Riemann Surfaces](ReasBook/Books/RiemannSurfaces_Forster_1981/)**<br><sub>Otto Forster (1981)</sub> | [`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Books/RiemannSurfaces_Forster_1981/) | Zichen Wang, Zaiwen Wen | [Docs](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/RiemannSurfaces_Forster_1981/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/books/riemannsurfaces_forster_1981/) &#124; [Theorem map](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/books/riemannsurfaces_forster_1981/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/riemannsurfaces_forster_1981/) |
| **[Computational Methods for Inverse Problems](ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/)**<br><sub>Curtis R. Vogel (2002)</sub> | [`v4.32.0`](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/) | Yifan Bai, Wanli Ma, Zichen Wang | Source only (excluded from the current release profile) |
| **[A Computational Introduction to Number Theory and Algebra](ReasBook/Books/AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008/)**<br><sub>Victor Shoup (Version 2, 2008)</sub> | [`v4.32.0`](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008/) | Yankun Wang (@yankunwang1028) | Source only (documentation and public theorem maps pending) |

## Papers

Titles open their catalog pages; version links open the Lean source directly.

Select a theorem in an interactive map to read its statement and inspect its dependencies. On desktop, drag the divider to resize the statement pane. On a phone, tap **Statement**. In either view, select **Natural-language statement** to expand or collapse the text.

### Open Questions Resolved by Our Team

The following papers present our team's solutions to previously open research
questions.

| Formalization | Source | Contributors | Resources |
| --- | :---: | --- | --- |
| **[On the nonconvergence of the DFP method](ReasBook/Papers/DFP_wolfe_local/)**<br><sub>Benqi Liu, Zichen Wang, Zaiwen Wen, Yaxiang Yuan, and Liwei Zhang</sub> | [`v4.32.0`](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/DFP_wolfe_local/) | Zichen Wang | [Theorem map](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp_wolfe_local/?view=paper) &#124; [Lean graph](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp_wolfe_local/?view=lean#strongWolfeCounterexample) &#124; [Lemma 4](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp_wolfe_local/?view=paper#mp18-lemma-4) &#124; [Docs](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/DFPWolfe/MP20251218/Paper.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-guide/) &#124; [Lean (20251218)](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Paper.lean) &#124; [Earlier arXiv version](https://arxiv.org/html/2608.21708v1) |
| ↳ **Center-manifold proof** | [Lean source](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/Paper.lean) | | [Docs](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/DFPWolfe/Paper.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/main-theorems/) &#124; [Archive](https://github.com/optpku/ReasBook/releases/tag/reasbook-site-20261205T153722Z-a231f3e9204f) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/dfp_wolfe_local/?proof=original) |
| ↳ **Polar proof (v21)** | [Lean source](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/V21/Paper.lean) | | [Docs](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/DFPWolfe/V21/Paper.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/v21-main/) &#124; [Archive](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp_wolfe_local/v21/?view=paper) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/dfp_wolfe_local/?proof=v21) |
| **[A Fixed-Penalty Linearized Augmented Lagrangian Method with Classical Multiplier Updates](ReasBook/Papers/TR_LALM_theory/)**<br><sub>Benqi Liu, Kangkang Deng, Zichen Wang, and Zaiwen Wen</sub> | [`v4.32.2`](https://github.com/optpku/ReasBook/tree/v4.32.2/ReasBook/Papers/TR_LALM_theory/) | Zichen Wang, Zaiwen Wen | [Docs](https://optpku.github.io/ReasBook/versions/v4.32.2/docs/ReasBook/TR_LALM_theory.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.32.2/papers/tr_lalm_theory/) &#124; [Theorem map](https://optpku.github.io/ReasBook/versions/v4.32.2/theorem-maps/papers/tr_lalm_theory/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/tr_lalm_theory/) |
| **[The Minimum Q-Order of BFGS with Exact Line Search Is One](ReasBook/Papers/BFGSMinimumQOrder_Liu_2026/)**<br><sub>Benqi Liu, Chenyi Li, and Zaiwen Wen (2026)</sub> | [`v4.32.2`](https://github.com/optpku/ReasBook/tree/v4.32.2/ReasBook/Papers/BFGSMinimumQOrder_Liu_2026/) | Chenyi Li<br><sub>Imported DFP infrastructure: Zichen Wang</sub> | [Docs](https://optpku.github.io/ReasBook/versions/v4.32.2/docs/ReasBook/BFGSMinimumQOrder_Liu_2026.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.32.2/papers/bfgsminimumqorder_liu_2026/) &#124; [Theorem map](https://optpku.github.io/ReasBook/versions/v4.32.2/theorem-maps/papers/bfgsminimumqorder_liu_2026/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/bfgsminimumqorder_liu_2026/) |
| **[Technical note: a counterexample to the Rockafellar sum conjecture on c₀](ReasBook/Papers/RockafellarSum_2026/)**<br><sub>Junyu Zhang, Jinbiao Chen, Zichen Wang, Benqi Liu, and Zaiwen Wen (2026)</sub> | [`v4.32.0`](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/RockafellarSum_2026/) | Zichen Wang | [Docs](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/RockafellarSum_2026/Paper.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/rockafellarsum_2026/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/rockafellarsum_2026/) &#124; [Note PDF](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/RockafellarSum_2026/note/rockafellar_sum_technical_note.pdf) &#124; [LaTeX](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/RockafellarSum_2026/note/rockafellar_sum_technical_note.tex) |
| **[The multiplier step size in classical two-block ADMM: convergence and counterexamples](ReasBook/Papers/glowinski_admm_counterexample/)**<br><sub>Benqi Liu, Qiming Dai, and Zaiwen Wen (2026)</sub> | [`v4.32.0`](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/glowinski_admm_counterexample/) | Qiming Dai | [Docs](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/glowinski_admm_counterexample/Paper.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.32.0/glowinski_admm_counterexample/paper/) &#124; [Theorem map](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/glowinski_admm_counterexample/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/glowinski_admm_counterexample/) &#124; [arXiv](https://arxiv.org/abs/2611.09169) |

### Other Formalized Papers

| Formalization | Source | Contributors | Resources |
| --- | :---: | --- | --- |
| **[On the limiting distribution of the number of unitary coprime pairs of random integers](ReasBook/Papers/UnitaryCoprimePairs_LiuLu_2026/)**<br><sub>Kui Liu and Meijie Lu (2026)</sub> | [`v4.32.0`](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/UnitaryCoprimePairs_LiuLu_2026/) | Yankun Wang | [Theorems 1.1 and 1.2 · partial coverage](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/UnitaryCoprimePairs_LiuLu_2026/README.md) |
| **[Higher-derivative conjectures of Sendov](ReasBook/Papers/HigherDerivativeSendov_2026/)**<br><sub>Mukhiddin Ismoilov, Zhiqiang Li, Karim Rakhimov, and Chengliang Tan (2026)</sub> | [`v4.32.0`](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/HigherDerivativeSendov_2026/) | Chengliang Tan | [Docs](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/HigherDerivativeSendov_2026/Paper.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/higherderivativesendov_2026/) &#124; [Paper theorem map](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/higherderivativesendov_2026/?view=paper) &#124; [Lean declaration map](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/higherderivativesendov_2026/?view=lean) &#124; [Static overview](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/HigherDerivativeSendov_2026/theorem-map/overview.svg) |
| **[Smooth Minimization of Non-Smooth Functions](ReasBook/Papers/SmoothMinimization_Nesterov_2004/)**<br><sub>Yurii Nesterov (2005)</sub> | [`v4.26.0`](https://github.com/optpku/ReasBook/tree/v4.26.0/ReasBook/Papers/SmoothMinimization_Nesterov_2004/)<br>[`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Papers/SmoothMinimization_Nesterov_2004/) | Wanli Ma, Zichen Wang, Zaiwen Wen | [Docs](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/SmoothMinimization_Nesterov_2004/Paper.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/papers/smoothminimization_nesterov_2004/) &#124; [Theorem map](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/papers/smoothminimization_nesterov_2004/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/smoothminimization_nesterov_2004/) |
| **[On Some Local Rings](ReasBook/Papers/OnSomeLocalRings_Maassaran_2025/)**<br><sub>Mohamad Maassarani (2025)</sub> | [`v4.26.0`](https://github.com/optpku/ReasBook/tree/v4.26.0/ReasBook/Papers/OnSomeLocalRings_Maassaran_2025/)<br>[`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Papers/OnSomeLocalRings_Maassaran_2025/) | Liang Xiao, Haochen Ju, Zichen Wang, Zaiwen Wen | [Docs](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/OnSomeLocalRings_Maassaran_2025/Paper.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/papers/onsomelocalrings_maassaran_2025/) &#124; [Theorem map](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/papers/onsomelocalrings_maassaran_2025/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/onsomelocalrings_maassaran_2025/) |

The Sendov paper proves that if all zeros of a complex polynomial of degree $n$ lie in the closed unit disk, then for every integer $1 \le s < n$, each zero lies within $2s/(s+1)$ of a zero of its $s$-th derivative. The case $s=1$ gives the [classical Sendov theorem](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/higherderivativesendov_2026/?view=paper#Sendov.Classical.sendov).

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md) for the human-facing contribution
procedure. Agent-assisted contributions can follow the
[ReasBook contributing skill](CONTRIBUTING/SKILL.md), which encodes the branch,
metadata, validation, and pull-request rules.

- Book and paper code lives on the registered version branch matching its Lean/mathlib toolchain; only registered stable `vX.Y.Z` versions are accepted.
- **Book and paper code is not merged to `main`.** `main` remains the cross-version catalog, while its link folders point to the corresponding version branches.
- PR base, PR title version, `ReasBook/lean-toolchain`, and book metadata (when applicable) must all match.
- Every published Lean file must retain verified code-author headers. The
  `author-headers` check is required on `main` and the protected version branches.
  Reader changes also run Chromium navigation and responsive-layout checks;
  these do not replace native Lean/Verso builds and full release acceptance.

## Lean Projects

<table>
<thead>
<tr>
<th scope="col">Category</th>
<th scope="col">Project</th>
<th scope="col">Description</th>
</tr>
</thead>
<tbody>
<tr>
<td scope="rowgroup">Formalization platform</td>
<td><a href="https://reaslab.io">ReasLab</a></td>
<td>An online Lean formalization platform for collaborative theorem development and verification.</td>
</tr>
<tr>
<td scope="rowgroup">Reading and review platform</td>
<td><a href="https://reasbook.reaslab.io/">ReasBook Reviewer</a></td>
<td>An online platform for reading formalized textbooks and papers, inspecting Lean source, documentation and theorem dependencies, and posting declaration-level review comments.</td>
</tr>
<tr>
<td rowspan="2" scope="rowgroup">Formalization project</td>
<td><a href="https://github.com/optsuite/optlib">Optlib</a></td>
<td>A Lean4 library for mathematical optimization, covering convex analysis, optimality conditions, and algorithm convergence.</td>
</tr>
<tr>
<td><a href="https://github.com/optpku/ReasBook">ReasBook</a></td>
<td>A Lean4 project for textbook and paper formalization, including both theorem proving and computational problems.</td>
</tr>
<tr>
<td rowspan="2" scope="rowgroup">Benchmark</td>
<td><a href="https://arxiv.org/abs/2602.01291">AMBER</a></td>
<td>A Lean4 benchmark for construction and verification in applied mathematics formalization, covering both theorem-proving and computational problems.</td>
</tr>
<tr>
<td><a href="https://github.com/optpku/CAM-Bench">CAM-Bench</a></td>
<td>A Lean4 benchmark for formal theorem proving in computational and applied mathematics.</td>
</tr>
<tr>
<td rowspan="3" scope="rowgroup">Autoformalization and theorem proving</td>
<td><a href="https://quokka.reaslab.io/">Quokka</a></td>
<td>An online system for automatically formalizing mathematical textbooks and research papers into Lean 4 projects.</td>
</tr>
<tr>
<td><a href="https://github.com/chenyili0818/SITA">SITA</a></td>
<td>A structure-to-instance autoformalization framework for generating Lean definitions/theorems with verification feedback.</td>
</tr>
<tr>
<td><a href="https://github.com/optsuite/lean-tools-mcp">lean-tools-mcp</a></td>
<td>A Lean MCP server with higher parallel throughput and lower memory usage for heavy imports (especially Mathlib).</td>
</tr>
</tbody>
</table>

## Publications

### Mathematical Formalization

- Wanli Ma, Zichen Wang,  Zaiwen Wen, *A Unified Framework for Formalizing Matrix Decomposition Proofs*. [(Paper)](https://arxiv.org/abs/2607.05874)
- Chenyi Li, Ziyu Wang, Wanyi He, Yuxuan Wu, Shengyang Xu, Zaiwen Wen. *Formalization of Complexity Analysis of the First-order Algorithms for Convex Optimization*, Journal of Automated Reasoning. [(Paper)](https://arxiv.org/abs/2403.11437)
- Chenyi Li, Zichen Wang, Yifan Bai, Yunxi Duan, Yuqing Gao, Pengfei Hao, Zaiwen Wen. *Formalization of Algorithms for Optimization with Block Structures*, Science in China Series A: Mathematics. [(Paper)](http://arxiv.org/abs/2503.18806)
- Chenyi Li, Shengyang Xu, Chumin Sun, Li Zhou, Zaiwen Wen. *Formalization of Optimality Conditions for Smooth Constrained Optimization Problems*. [(Paper)](https://arxiv.org/abs/2503.18821)
- Chenyi Li, Zaiwen Wen. *An Introduction to Mathematics Formalization Based on Lean*. [(Manuscript)](https://faculty.bicmr.pku.edu.cn/~wenzw/paper/OptLean.pdf)

### Autoformalization and Automated Theorem Proving

- Wentao Long, Yunfei Zhang, Chenyi Li, Zaiwen Wen, *MECA: A Mechanism-Centered Agent for Constructing Well-Specified and Valuable Mathematical Conjectures*. [(Paper)](https://arxiv.org/abs/2607.27709)
- Chenyi Li, Yanchen Nie, Zhenyu Ming, Gong Zhang, Kun Yuan, Zaiwen Wen. *OptProver: Bridging Olympiad and Optimization through Continual Training in Formal Theorem Proving*, ICML 2026. [(Paper)](https://arxiv.org/abs/2604.23712)
- Zichen Wang, Wanli Ma, Zhenyu Ming, Gong Zhang, Kun Yuan, Zaiwen Wen. *M2F: Automated Formalization of Mathematical Literature at Scale*. [(Paper)](https://arxiv.org/abs/2602.17016)
- Ziyu Wang, Bowen Yang, Chenyi Li, Yuan Zhang, Shihao Zhou, Bin Dong, Zaiwen Wen. *Translating Informal Proofs into Formal Proofs Using a Chain of States*. [(Paper)](https://arxiv.org/abs/2512.10317)
- Chenyi Li, Wanli Ma, Zichen Wang, Zaiwen Wen. *SITA: A Framework for Structure-to-Instance Theorem Autoformalization*, AAAI 2026. [(Paper)](https://arxiv.org/abs/2511.10356)

### Theorem-Proof Checking

- Ziyu Wang, Qiming Dai, Yishan Wu, Zaiwen Wen. *FaithSieve: Fine-Grained Evaluation of Math Proofs with Faithful Formal Evidence*. [(Paper)](https://arxiv.org/abs/2608.26310)
- Ziyu Wang, Qiming Dai, Chenyi Li, Zaiwen Wen, *Beyond Formal Correctness: Structure-Aware Evaluation of Informal–Formal Proof Correspondence* Public reading link not listed.

### Premise Selection

- Zichen Wang, Anjie Dong, Zaiwen Wen. *Tree-Based Premise Selection for Lean4*, NeurIPS 2025. [(Paper)](https://neurips.cc/virtual/2025/loc/san-diego/poster/116011)
- Shu Miao, Zichen Wang, Anjie Dong, Yishan Wu, Weixi Zhang, Zaiwen Wen. *Directed Multi-Relational GCNs for Premise Selection*. Public reading link not listed.

### Benchmark

- Bowen Yang, Yi Yuan, Chenyi Li, Ziyu Wang, Liangqi Li, Bo Zhang, Zhe Li, Zaiwen Wen. *Construction-Verification: A Benchmark for Applied Mathematics in Lean 4*. [(Paper)](https://arxiv.org/abs/2602.01291)
- Wentao Long, Yunfei Zhang, Chenyi Li, Li Zhou, Chumin Sun, Zaiwen Wen. *CAM-Bench: A Benchmark for Computational and Applied Mathematics in Lean*. [(Paper)](https://arxiv.org/abs/2605.17255)

## Contributors

- Chenyi Li, School of Mathematical Sciences, Peking University, China (`lichenyi@stu.pku.edu.cn`)
- Wanli Ma, Beijing International Center for Mathematical Research, Peking University, China (`wlma@pku.edu.cn`)
- Zichen Wang, School of Mathematical Sciences, Peking University, China (`zichenwang25@stu.pku.edu.cn`)
- Ziyu Wang, School of Mathematical Sciences, Peking University, China (`wangziyu-edu@stu.pku.edu.cn`)
- Zaiwen Wen, Beijing International Center for Mathematical Research, Peking University, China (`wenzw@pku.edu.cn`)
- Yifan Bai, Anjie Dong, Yunxi Duan, Xinyi Guo, Pengfei Hao, Yuhao Jiang, Gongxun Li, Yantao Li, Wentao Long, Zebo Liu, Zhenxi Liu, Siyuan Ma, Guangxuan Pan, Siyuan Shao, Weiran Shi, Junren Si, Xuran Sun, Xuan Tang, Feiming Wang, Yijie Wang, Zhiyan Wang, Zixi Wang, Suwu Wu, Mingyue Xu, Lurong Yang, Yunfei Zhang, Jian Yu, Changyun Zou

## Citation

If you use ReasBook, please cite both the M2F paper and the repository:

M2F paper:

```bibtex
@misc{wang2026m2f,
  author        = {Zichen Wang and Wanli Ma and Zhenyu Ming and Gong Zhang and
                   Kun Yuan and Zaiwen Wen},
  title         = {{M2F}: Automated Formalization of Mathematical Literature at Scale},
  year          = {2026},
  eprint        = {2602.17016},
  archivePrefix = {arXiv},
  primaryClass  = {cs.AI},
  doi           = {10.48550/arXiv.2602.17016},
  url           = {https://arxiv.org/abs/2602.17016}
}
```

ReasBook software:

```bibtex
@software{reasbook2026,
  author  = {{ReasBook Contributors}},
  title   = {{ReasBook}: Formalizations of Mathematical Textbooks and
             Research Papers in {Lean 4}},
  year    = {2026},
  url     = {https://github.com/optpku/ReasBook},
  license = {Apache-2.0}
}
```

When referring to a particular formalization, also cite the original book or
paper and record the ReasBook project directory, version branch, and full
commit SHA. For example: `v4.30.0`, `ReasBook/Books/<project>/`, and the output
of `git rev-parse HEAD`. This repository also provides
[`CITATION.cff`](CITATION.cff) for citation tools and GitHub's citation
interface.

## License

ReasBook uses the [Apache License 2.0](LICENSE), matching mathlib. Unless an
individual file carries a different notice, this license covers ReasBook
content on every official branch and in all copies and forks derived from this
repository. Fork-specific additions and third-party dependencies remain subject
to their respective license notices.
