# ReasBook

[English](README.md) | **简体中文**

阅读与评审网站: [https://reasbook.reaslab.io](https://reasbook.reaslab.io/)

[静态文档与 Verso](https://optpku.github.io/ReasBook/) ·
[阅读与评审](https://reasbook.reaslab.io/review/)

**ReasBook** 是一个使用 Lean 4 对数学教材和研究论文进行形式化的项目。它在保留原始文献结构的同时，生成可由机器检查的命题与证明。请通过下方书籍和论文表格中的 Docs（文档）、Verso 和已发布的定理依赖图链接浏览各项目。

使用我们的在线系统 [Quokka](https://quokka.reaslab.io/)，将数学教材和研究论文自动形式化为 Lean 4 项目。

## 在线阅读与评审

[ReasBook Reviewer](https://reasbook.reaslab.io/) 是本项目的在线阅读与评审平台，
面向已形式化的数学教材和研究论文。[进入评审平台](https://reasbook.reaslab.io/review/)，
选择书籍或论文，即可查看其中的定义、定理和证明。

- 对照阅读 Lean 源代码与已提供的 Docs、Verso 文档。
- 浏览定理依赖图，查看命题与证明之间的依赖关系。
- 通过 ReasLab 登录后，对具体声明发表评论和评审意见；阅读无需注册或登录。

文档与依赖图的可用性取决于所选项目及具体声明。
[静态文档与 Verso](https://optpku.github.io/ReasBook/) 也提供独立入口。
自行部署请参阅[部署阅读与评审平台](#部署阅读与评审平台)。

## 工具链分支

| 分支 | Lean/mathlib | 注册状态 | 书籍/论文 |
| --- | --- | --- | ---: |
| `v4.32.0` | `v4.32.0` | 活跃 | 1 / 4 |
| `v4.32.2` | `v4.32.2` | 活跃 | 0 / 2 |
| `v4.30.0` | `v4.30.0` | 活跃 | 9 / 2 |
| `v4.26.0` | `v4.26.0` | 活跃 | 4 / 2 |
| `v4.29.0` | `v4.29.0` | 历史分支，未纳入活跃注册表 | 1 / 0 |

`main` 是跨版本目录。源代码保留在已注册的版本分支上；下方的轻量链接目录使每个条目都可以从 `main` 分支找到。历史 `v4.29.0` 分支单独保留 Klenke 源码，未纳入已发布站点。

注册状态包括：`空`（不纳入活跃发布）、`活跃`（接受 PR 并纳入发布计划）、`冻结`（保留但不再接收新书）和 `归档`（仅保留历史记录）。数量统计的是源代码目录，因此 `空` 分支上的数量也可能不为零。

## main 分支索引目录

这些索引中的每个目录都是一本书或一篇论文的入口页。打开目录后，可以通过醒目的源代码链接进入精确的版本分支和项目目录。

- [书籍](https://github.com/optpku/ReasBook/tree/main/ReasBook/Books/)
- [论文](https://github.com/optpku/ReasBook/tree/main/ReasBook/Papers/)

## 架构

ReasBook 将带版本的数学源代码、跨版本工具和生成产物分开管理：

| 路径 | 职责 |
| --- | --- |
| `ReasBook/` | 位于对应版本分支上的 Lean 源代码 |
| `ReasBookWeb/` | Verso 站点外壳和目录生成 |
| `apps/reasbook-reviewer/` | 公开阅读、源码/文档/依赖图查看与登录后评论评审 |
| `sdk/` | 可复用的构建、Verso、定理图、比较器和部署 API |
| `scripts/` | 仓库专用的轻量构建与 Pages 适配器 |
| `config/` | 工具链注册表、canonical 版本、发布配置和 schema |

生成的站点、Lake 产物、日志和发布状态均位于检出目录之外的指定缓存根目录中。Git 历史只保存源代码和配置，不保存生成站点。不可变发布与回滚模型记录在 [ADR-0001](docs/decisions/0001-static-release-pipeline.md) 中。

## 快速开始

请浏览下方书籍和论文表格选择一个形式化项目。每个条目都记录了精确的版本分支、源代码目录和可用文档；需要检查 Lean 源码时，请进入相匹配的版本分支。

### 使用 Git 只下载一本书

Lean 源码位于版本分支。先在下方书籍表格中找到目标书籍，并从源代码链接确认
版本分支和目录。Git 2.25 或更高版本可通过 sparse checkout 只下载该书内容，
无需取得其他书籍的文件。下面的命令以 `v4.30.0` 分支的 **Analysis II** 为例：

```bash
git clone --filter=blob:none --sparse --depth 1 --branch v4.30.0 --single-branch https://github.com/optpku/ReasBook.git ReasBook-Analysis2
cd ReasBook-Analysis2
git sparse-checkout set ReasBook/Books/Analysis2_Tao_2022
git branch --show-current
git sparse-checkout list
```

最后两条命令应分别显示 `v4.30.0` 和
`ReasBook/Books/Analysis2_Tao_2022`。之后在该克隆目录运行
`git pull --ff-only`，即可获取这个版本分支的后续提交。下载其他书籍时，请把
分支和目录替换成相应源代码链接中的准确值；路径区分大小写。下载论文的步骤
相同，只需使用对应的 `ReasBook/Papers/<目录>` 路径。

本地开发、文档生成、比较和静态站点部署请使用对应能力的 SDK 指南：

| 能力 | 指南 |
| --- | --- |
| Lean 构建与可达项目文档 | [Build SDK](sdk/build/README.md) |
| Verso 站点与 literate 页面 | [Verso SDK](sdk/verso/README.md) · [Verso 上游仓库](https://github.com/leanprover/verso) |
| 定理依赖图 | [Theorem graph SDK](sdk/theorem_graph/README.md) |
| Challenge/Solution 比较 | [Comparator SDK](sdk/comparator/README.md) · [Comparator 上游仓库](https://github.com/leanprover/comparator) |
| 多阶段部署与发布组装 | [Deploy SDK](sdk/deploy/README.md) |

各项操作命令请参阅对应能力的 SDK 指南。本 README 是对外的项目总目录，集中提供各项目的 Docs（文档）、Verso 和已发布的定理依赖图入口。

## 部署阅读与评审平台

[ReasBook Reviewer](apps/reasbook-reviewer/README.md) 是本仓库的一部分，复用
SDK 已生成的书籍、论文和证据缓存，并支持登录后发表评论和评审意见。
在仓库根目录使用 Python 3.11+：

```bash
python3.11 -m venv apps/reasbook-reviewer/.venv
apps/reasbook-reviewer/.venv/bin/python -m pip install -r apps/reasbook-reviewer/requirements.txt
export REASBOOK_CACHE_ROOT=/srv/reasbook-cache
apps/reasbook-reviewer/start_server.sh
```

将 `REASBOOK_CACHE_ROOT` 指向已经构建好的缓存目录即可复用产物，启动服务器不会
执行 Lean 编译。打开 <http://127.0.0.1:8876/ReasBook/>；空缓存会显示索引待生成，
阅读无需登录，发表评论需要认证。[部署指南](apps/reasbook-reviewer/README.md#container-deployment)
包含 Docker Compose、评论数据库持久化和 ReasLab 登录配置。
GitHub Pages 继续发布静态站点，公众评论需要运行 reviewer 后端。

## 赞助单位

- 北京大学北京国际数学研究中心
- 大湾区大学
- 华为
- iQuest Research
- 中俄数学中心
- 国家自然科学基金委员会

## 书籍

点击标题可打开目录页；点击版本可直接打开 Lean 源代码。

| 形式化项目 | 源代码 | 贡献者 | 资源 |
| --- | :---: | --- | --- |
| **[A Concise Course in Algebraic Topology](ReasBook/Books/AlgebraicTopology_May_1999/)**<br><sub>J. Peter May (1999)</sub> | [`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Books/AlgebraicTopology_May_1999/) | Ze Yuan, Zichen Wang, Zaiwen Wen | [文档](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/AlgebraicTopology_May_1999/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/books/algebraictopology_may_1999/) &#124; [定理依赖图](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/books/algebraictopology_may_1999/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/algebraictopology_may_1999/) |
| **[Analysis II](ReasBook/Books/Analysis2_Tao_2022/)**<br><sub>Terence Tao（第 4 版，2022）</sub> | [`v4.26.0`](https://github.com/optpku/ReasBook/tree/v4.26.0/ReasBook/Books/Analysis2_Tao_2022/)<br>[`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Books/Analysis2_Tao_2022/) | <details><summary>9 contributors</summary><sub>Chenyi Li, Min Cui, Qiming Dai, Shu Miao, Wanli Ma, Yi Yuan, Zichen Wang, Ziyu Wang, Zaiwen Wen</sub></details> | [文档](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/Analysis2_Tao_2022/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/books/analysis2_tao_2022/) &#124; [定理依赖图](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/books/analysis2_tao_2022/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/analysis2_tao_2022/) |
| **[Combinatorial Group Theory](ReasBook/Books/CombinatorialGroupTheory_Magnus_2004/)**<br><sub>Lyndon 与 Schupp (1977)</sub> | [`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Books/CombinatorialGroupTheory_Magnus_2004/) | Zichen Wang, Zaiwen Wen | [文档](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/CombinatorialGroupTheory_Magnus_2004/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/books/combinatorialgrouptheory_magnus_2004/) &#124; [定理依赖图](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/books/combinatorialgrouptheory_magnus_2004/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/combinatorialgrouptheory_magnus_2004/) |
| **[Convex Analysis](ReasBook/Books/ConvexAnalysis_Rockafellar_1970/)**<br><sub>R. Tyrrell Rockafellar (1970)</sub> | [`v4.26.0`](https://github.com/optpku/ReasBook/tree/v4.26.0/ReasBook/Books/ConvexAnalysis_Rockafellar_1970/) | <details><summary>22 contributors</summary><sub>Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, Zaiwen Wen, xdedlhqhw</sub></details> | [文档](https://optpku.github.io/ReasBook/versions/v4.26.0/docs/ReasBook/Books/ConvexAnalysis_Rockafellar_1970/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.26.0/books/convexanalysis_rockafellar_1970/) &#124; [定理依赖图](https://optpku.github.io/ReasBook/versions/v4.26.0/theorem-maps/books/convexanalysis_rockafellar_1970/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/convexanalysis_rockafellar_1970/) |
| **[Convex Analysis and Monotone Operator Theory in Hilbert Spaces](ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/)**<br><sub>Bauschke 与 Combettes（第 2 版，2017）</sub> | [`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/) | Yifan Bai, Zichen Wang, Zaiwen Wen | [文档](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/books/convexanalysismonotoneoperators_bauschkecombettes_2017/) &#124; [定理依赖图](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/books/convexanalysismonotoneoperators_bauschkecombettes_2017/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/convexanalysismonotoneoperators_bauschkecombettes_2017/) |
| **[First-Order Methods in Optimization](ReasBook/Books/FirstOrderMethodsOptimization_Beck_2017/)**<br><sub>Amir Beck (2017)</sub> | [`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Books/FirstOrderMethodsOptimization_Beck_2017/) | <details><summary>9 contributors</summary><sub>Shu Miao, Zichen Wang, Zaiwen Wen, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma</sub></details> | [文档](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/FirstOrderMethodsOptimization_Beck_2017/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/books/firstordermethodsoptimization_beck_2017/) &#124; [定理依赖图](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/books/firstordermethodsoptimization_beck_2017/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/firstordermethodsoptimization_beck_2017/) |
| **[Integer Programming](ReasBook/Books/IntegerProgramming_Conforti_2014/)**<br><sub>Conforti、Cornuejols 与 Zambelli (2014)</sub> | [`v4.26.0`](https://github.com/optpku/ReasBook/tree/v4.26.0/ReasBook/Books/IntegerProgramming_Conforti_2014/)<br>[v4.30.0 候选](https://github.com/TropicalFatFish/ReasBook-integer-programming/tree/book/integer-programming-v4.30.0/ReasBook/Books/IntegerProgramming_Conforti_2014/) | <details><summary>38 contributors</summary><sub>Binghe Huang, Chenglin Li, Chenrui Yang, Chenxi Liu, Congyuan Lei, Dongye Song, Fuzhi Wang, Haodong Zhang, Jiangnan Song, Jinmin Song, Junze Qiao, Junzhe Lai, Kaiwen He, Liming Han, Lurong Yang, Meng Zhou, Pengqi Lei, Renran Luo, Siyan Chen, Wangqi Liu, Wenxin Zeng, Wanli Ma, Wenxuan Wu, Xinru Zhu, Xu Han, Xutianshi Tao, Yichao Guo, Youyou Qin, Yuhan Zhang, Yushen Guo, Yutong Zhang, Ze Zhai, Zheng Ma, Zhiyong Chen, Zichen Wang, Zichen Xu, Zihao Liu, Zaiwen Wen</sub></details> | [文档](https://optpku.github.io/ReasBook/versions/v4.26.0/docs/ReasBook/Books/IntegerProgramming_Conforti_2014/Book.html) &#124; v4.26.0：项目骨架；尚无命题或 Verso 阅读页<br><sub>v4.30.0 候选：源码已提交 [PR #123](https://github.com/optpku/ReasBook/pull/123)；完整入口编译及 3 项公理输出待完成；形式化贡献者：Ziyu Wang, Zaiwen Wen；DPRM 上游作者：Cameron Freer</sub> |
| **[Introduction to Real Analysis, Volume I](ReasBook/Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/)**<br><sub>Jiri Lebl（v6.2，2025）</sub> | [`v4.26.0`](https://github.com/optpku/ReasBook/tree/v4.26.0/ReasBook/Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/)<br>[`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/) | Zichen Wang, Zaiwen Wen | [文档](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/books/introductiontorealanalysisvolumei_jirilebl_2025/) &#124; [定理依赖图](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/books/introductiontorealanalysisvolumei_jirilebl_2025/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/introductiontorealanalysisvolumei_jirilebl_2025/) |
| **[Lectures on Convex Optimization](ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/)**<br><sub>Yurii Nesterov (2nd ed., 2018)</sub> | [`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/) | Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long | [文档](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/books/introductorylecturesonconvexoptimization_nesterov_2004/) &#124; [定理依赖图](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/books/introductorylecturesonconvexoptimization_nesterov_2004/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/introductorylecturesonconvexoptimization_nesterov_2004/) |
| **[Optimization Theory and Methods: Nonlinear Programming](ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/)**<br><sub>Wenyu Sun 与 Ya-xiang Yuan (2006)</sub> | [`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/) | Chenyi Li, Wanli Ma, Zichen Wang | [文档](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/OptimizationTheoryAndMethods_SunYuan_2006/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/books/optimizationtheoryandmethods_sunyuan_2006/) &#124; [定理依赖图](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/books/optimizationtheoryandmethods_sunyuan_2006/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/optimizationtheoryandmethods_sunyuan_2006/) |
| **[Probability Theory: A Comprehensive Course](ReasBook/Books/ProbabilityTheory_Klenke_2020/)**<br><sub>Achim Klenke（第 3 版，2020）</sub> | [`v4.29.0`](https://github.com/optpku/ReasBook/tree/v4.29.0/ReasBook/Books/ProbabilityTheory_Klenke_2020/) | Xuanzhi Ren, Zichen Wang | 仅源代码（不包含在当前发布配置中） |
| **[Lectures on Riemann Surfaces](ReasBook/Books/RiemannSurfaces_Forster_1981/)**<br><sub>Otto Forster (1981)</sub> | [`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Books/RiemannSurfaces_Forster_1981/) | Zichen Wang, Zaiwen Wen | [文档](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/RiemannSurfaces_Forster_1981/Book.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/books/riemannsurfaces_forster_1981/) &#124; [定理依赖图](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/books/riemannsurfaces_forster_1981/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/riemannsurfaces_forster_1981/) |
| **[Computational Methods for Inverse Problems](ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/)**<br><sub>Curtis R. Vogel (2002)</sub> | [`v4.32.0`](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/) | Yifan Bai, Wanli Ma, Zichen Wang | 仅源代码（不包含在当前发布配置中） |
| **[A Computational Introduction to Number Theory and Algebra](ReasBook/Books/AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008/)**<br><sub>Victor Shoup（Version 2，2008）</sub> | [`v4.32.0`](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Books/AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008/) | Yankun Wang (@yankunwang1028) | 仅源码（文档和公开定理图待发布） |

## 论文

点击标题可打开目录页；点击版本可直接打开 Lean 源代码。

在交互式定理图中选中一个定理，即可阅读陈述、查看证明依赖。在桌面端可拖动分隔线调整正文栏宽度。在手机上点 **Statement** 打开正文。点击 **Natural-language statement** 可展开或收起陈述。

### 我们解决的开放问题

以下论文给出了本团队对既有开放研究问题的解答。

| 形式化项目 | 源代码 | 贡献者 | 资源 |
| --- | :---: | --- | --- |
| **[On the nonconvergence of the DFP method](ReasBook/Papers/DFP_wolfe_local/)**<br><sub>Benqi Liu、Zichen Wang、Zaiwen Wen、Yaxiang Yuan 与 Liwei Zhang</sub> | [`v4.32.0`](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/DFP_wolfe_local/) | Zichen Wang | [交互式定理图](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp_wolfe_local/?view=paper) &#124; [Lean 依赖图](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp_wolfe_local/?view=lean#strongWolfeCounterexample) &#124; [引理 4](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp_wolfe_local/?view=paper#mp18-lemma-4) &#124; [文档](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/DFPWolfe/MP20251218/Paper.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/mp20251218-guide/) &#124; [Lean（20251218）](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Paper.lean) &#124; [早期 arXiv 版本](https://arxiv.org/html/2608.21708v1) |
| ↳ **中心流形证明** | [Lean 源码](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/Paper.lean) | | [Docs](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/DFPWolfe/Paper.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/main-theorems/) &#124; [资料存档](https://github.com/optpku/ReasBook/releases/tag/reasbook-site-20261205T153722Z-a231f3e9204f) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/dfp_wolfe_local/?proof=original) |
| ↳ **极坐标证明（v21）** | [Lean 源码](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/V21/Paper.lean) | | [Docs](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/DFPWolfe/V21/Paper.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/sections/v21-main/) &#124; [资料存档](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp_wolfe_local/v21/?view=paper) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/dfp_wolfe_local/?proof=v21) |
| **[A Fixed-Penalty Linearized Augmented Lagrangian Method with Classical Multiplier Updates](ReasBook/Papers/TR_LALM_theory/)**<br><sub>Benqi Liu、Kangkang Deng、Zichen Wang 与 Zaiwen Wen</sub> | [`v4.32.2`](https://github.com/optpku/ReasBook/tree/v4.32.2/ReasBook/Papers/TR_LALM_theory/) | Zichen Wang, Zaiwen Wen | [文档](https://optpku.github.io/ReasBook/versions/v4.32.2/docs/ReasBook/TR_LALM_theory.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.32.2/papers/tr_lalm_theory/) &#124; [定理依赖图](https://optpku.github.io/ReasBook/versions/v4.32.2/theorem-maps/papers/tr_lalm_theory/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/tr_lalm_theory/) |
| **[The Minimum Q-Order of BFGS with Exact Line Search Is One](ReasBook/Papers/BFGSMinimumQOrder_Liu_2026/)**<br><sub>Benqi Liu、Chenyi Li 与 Zaiwen Wen (2026)</sub> | [`v4.32.2`](https://github.com/optpku/ReasBook/tree/v4.32.2/ReasBook/Papers/BFGSMinimumQOrder_Liu_2026/) | Chenyi Li<br><sub>Imported DFP infrastructure: Zichen Wang</sub> | [文档](https://optpku.github.io/ReasBook/versions/v4.32.2/docs/ReasBook/BFGSMinimumQOrder_Liu_2026.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.32.2/papers/bfgsminimumqorder_liu_2026/) &#124; [定理依赖图](https://optpku.github.io/ReasBook/versions/v4.32.2/theorem-maps/papers/bfgsminimumqorder_liu_2026/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/bfgsminimumqorder_liu_2026/) |
| **[Technical note: a counterexample to the Rockafellar sum conjecture on c₀](ReasBook/Papers/RockafellarSum_2026/)**<br><sub>Junyu Zhang, Jinbiao Chen, Zichen Wang, Benqi Liu, and Zaiwen Wen (2026)</sub> | [`v4.32.0`](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/RockafellarSum_2026/) | Zichen Wang | [文档](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/RockafellarSum_2026/Paper.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/rockafellarsum_2026/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/rockafellarsum_2026/) &#124; [Note PDF](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/RockafellarSum_2026/note/rockafellar_sum_technical_note.pdf) &#124; [LaTeX](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/RockafellarSum_2026/note/rockafellar_sum_technical_note.tex) |
| **[The multiplier step size in classical two-block ADMM: convergence and counterexamples](ReasBook/Papers/glowinski_admm_counterexample/)**<br><sub>Benqi Liu、Qiming Dai 与 Zaiwen Wen (2026)</sub> | [`v4.32.0`](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/glowinski_admm_counterexample/) | Qiming Dai | [文档](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/glowinski_admm_counterexample/Paper.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.32.0/glowinski_admm_counterexample/paper/) &#124; [定理依赖图](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/glowinski_admm_counterexample/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/glowinski_admm_counterexample/) &#124; [arXiv](https://arxiv.org/abs/2611.09169) |

### 其他已形式化论文

| 形式化项目 | 源代码 | 贡献者 | 资源 |
| --- | :---: | --- | --- |
| **[On the limiting distribution of the number of unitary coprime pairs of random integers](ReasBook/Papers/UnitaryCoprimePairs_LiuLu_2026/)**<br><sub>Kui Liu 与 Meijie Lu (2026)</sub> | [`v4.32.0`](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/UnitaryCoprimePairs_LiuLu_2026/) | Yankun Wang | [定理 1.1 与 1.2 已证，部分辅助命题待证](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/UnitaryCoprimePairs_LiuLu_2026/README.md) |
| **[Higher-derivative conjectures of Sendov](ReasBook/Papers/HigherDerivativeSendov_2026/)**<br><sub>Mukhiddin Ismoilov、Zhiqiang Li、Karim Rakhimov 与 Chengliang Tan (2026)</sub> | [`v4.32.0`](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/HigherDerivativeSendov_2026/) | Chengliang Tan | [文档](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/HigherDerivativeSendov_2026/Paper.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/higherderivativesendov_2026/) &#124; [论文定理图](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/higherderivativesendov_2026/?view=paper) &#124; [Lean 声明依赖图](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/higherderivativesendov_2026/?view=lean) &#124; [静态概览](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/HigherDerivativeSendov_2026/theorem-map/overview.svg) |
| **[Smooth Minimization of Non-Smooth Functions](ReasBook/Papers/SmoothMinimization_Nesterov_2004/)**<br><sub>Yurii Nesterov (2005)</sub> | [`v4.26.0`](https://github.com/optpku/ReasBook/tree/v4.26.0/ReasBook/Papers/SmoothMinimization_Nesterov_2004/)<br>[`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Papers/SmoothMinimization_Nesterov_2004/) | Wanli Ma, Zichen Wang, Zaiwen Wen | [文档](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/SmoothMinimization_Nesterov_2004/Paper.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/papers/smoothminimization_nesterov_2004/) &#124; [定理依赖图](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/papers/smoothminimization_nesterov_2004/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/smoothminimization_nesterov_2004/) |
| **[On Some Local Rings](ReasBook/Papers/OnSomeLocalRings_Maassaran_2025/)**<br><sub>Mohamad Maassarani (2025)</sub> | [`v4.26.0`](https://github.com/optpku/ReasBook/tree/v4.26.0/ReasBook/Papers/OnSomeLocalRings_Maassaran_2025/)<br>[`v4.30.0`](https://github.com/optpku/ReasBook/tree/v4.30.0/ReasBook/Papers/OnSomeLocalRings_Maassaran_2025/) | Liang Xiao, Haochen Ju, Zichen Wang, Zaiwen Wen | [文档](https://optpku.github.io/ReasBook/versions/v4.30.0/docs/ReasBook/OnSomeLocalRings_Maassaran_2025/Paper.html) &#124; [Verso](https://optpku.github.io/ReasBook/versions/v4.30.0/papers/onsomelocalrings_maassaran_2025/) &#124; [定理依赖图](https://optpku.github.io/ReasBook/versions/v4.30.0/theorem-maps/papers/onsomelocalrings_maassaran_2025/) &#124; [Reviewer](https://reasbook.reaslab.io/review/books/onsomelocalrings_maassaran_2025/) |

Sendov 论文证明，若一个 $n$ 次复多项式的所有零点都在闭单位圆盘内，则对每个满足 $1 \le s < n$ 的整数 $s$，每个零点到某个 $s$ 阶导数零点的距离都不超过 $2s/(s+1)$。取 $s=1$ 即得[经典 Sendov 定理](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/higherderivativesendov_2026/?view=paper#Sendov.Classical.sendov)。

## 贡献指南

人类贡献流程见 [CONTRIBUTING.md](CONTRIBUTING.md)。使用 coding agent 时，可遵循 [ReasBook contributing skill](CONTRIBUTING/SKILL.md)；其中记录了分支、元数据、验证和 pull request 规则。

- 书籍和论文代码位于与其 Lean/mathlib 工具链相匹配的已注册版本分支；仅接受已注册的稳定 `vX.Y.Z` 版本。
- **书籍和论文代码不合并到 `main`。** `main` 始终作为跨版本目录，其中的链接目录指向对应版本分支。
- PR 的目标分支、PR 标题中的版本、`ReasBook/lean-toolchain` 和书籍元数据（如适用）必须完全一致。
- 每份公开 Lean 文件都必须保留经核实的代码作者署名；`main` 和受保护的版本分支均要求 `author-headers` 检查通过。阅读站改动另有 Chromium 导航及响应式布局检查，但不能代替原生 Lean/Verso 构建与完整发布验收。

## Lean 项目

<table>
<thead>
<tr>
<th scope="col">类别</th>
<th scope="col">项目</th>
<th scope="col">简介</th>
</tr>
</thead>
<tbody>
<tr>
<td scope="rowgroup">形式化平台</td>
<td><a href="https://reaslab.io">ReasLab</a></td>
<td>用于协作式定理开发和验证的在线 Lean 形式化平台。</td>
</tr>
<tr>
<td scope="rowgroup">阅读与评审平台</td>
<td><a href="https://reasbook.reaslab.io/">ReasBook Reviewer</a></td>
<td>面向形式化教材和论文的在线阅读与评审平台，支持查看 Lean 源代码、文档和定理依赖关系，并针对具体声明提交评审意见。</td>
</tr>
<tr>
<td rowspan="2" scope="rowgroup">形式化项目</td>
<td><a href="https://github.com/optsuite/optlib">Optlib</a></td>
<td>面向数学优化的 Lean 4 库，涵盖凸分析、最优性条件和算法收敛性。</td>
</tr>
<tr>
<td><a href="https://github.com/optpku/ReasBook">ReasBook</a></td>
<td>面向教材和论文形式化的 Lean 4 项目，同时覆盖定理证明和计算问题。</td>
</tr>
<tr>
<td rowspan="2" scope="rowgroup">基准测试</td>
<td><a href="https://arxiv.org/abs/2602.01291">AMBER</a></td>
<td>面向应用数学形式化中构造与验证任务的 Lean 4 基准，同时覆盖定理证明和计算问题。</td>
</tr>
<tr>
<td><a href="https://github.com/optpku/CAM-Bench">CAM-Bench</a></td>
<td>面向计算与应用数学形式化定理证明的 Lean 4 基准。</td>
</tr>
<tr>
<td rowspan="3" scope="rowgroup">自动形式化与定理证明</td>
<td><a href="https://quokka.reaslab.io/">Quokka</a></td>
<td>将数学教材和研究论文自动形式化为 Lean 4 项目的在线系统。</td>
</tr>
<tr>
<td><a href="https://github.com/chenyili0818/SITA">SITA</a></td>
<td>一种结构到实例的自动形式化框架，利用验证反馈生成 Lean 定义和定理。</td>
</tr>
<tr>
<td><a href="https://github.com/optsuite/lean-tools-mcp">lean-tools-mcp</a></td>
<td>Lean MCP 服务器，在重型 import（尤其是 Mathlib）场景中提供更高并行吞吐和更低内存占用。</td>
</tr>
</tbody>
</table>

## 研究成果

### 数学形式化

- Wanli Ma, Zichen Wang, Zaiwen Wen, *A Unified Framework for Formalizing Matrix Decomposition Proofs*. [(论文)](https://arxiv.org/abs/2607.05874)
- Chenyi Li, Ziyu Wang, Wanyi He, Yuxuan Wu, Shengyang Xu, Zaiwen Wen. *Formalization of Complexity Analysis of the First-order Algorithms for Convex Optimization*, Journal of Automated Reasoning. [(论文)](https://arxiv.org/abs/2403.11437)
- Chenyi Li, Zichen Wang, Yifan Bai, Yunxi Duan, Yuqing Gao, Pengfei Hao, Zaiwen Wen. *Formalization of Algorithms for Optimization with Block Structures*, Science in China Series A: Mathematics. [(论文)](http://arxiv.org/abs/2503.18806)
- Chenyi Li, Shengyang Xu, Chumin Sun, Li Zhou, Zaiwen Wen. *Formalization of Optimality Conditions for Smooth Constrained Optimization Problems*. [(论文)](https://arxiv.org/abs/2503.18821)
- Chenyi Li, Zaiwen Wen. *An Introduction to Mathematics Formalization Based on Lean*. [(稿件)](https://faculty.bicmr.pku.edu.cn/~wenzw/paper/OptLean.pdf)

### 自动形式化与自动定理证明

- Wentao Long, Yunfei Zhang, Chenyi Li, Zaiwen Wen, *MECA: A Mechanism-Centered Agent for Constructing Well-Specified and Valuable Mathematical Conjectures*. [(论文)](https://arxiv.org/abs/2607.27709)
- Chenyi Li, Yanchen Nie, Zhenyu Ming, Gong Zhang, Kun Yuan, Zaiwen Wen. *OptProver: Bridging Olympiad and Optimization through Continual Training in Formal Theorem Proving*, ICML 2026. [(论文)](https://arxiv.org/abs/2604.23712)
- Zichen Wang, Wanli Ma, Zhenyu Ming, Gong Zhang, Kun Yuan, Zaiwen Wen. *M2F: Automated Formalization of Mathematical Literature at Scale*. [(论文)](https://arxiv.org/abs/2602.17016)
- Ziyu Wang, Bowen Yang, Chenyi Li, Yuan Zhang, Shihao Zhou, Bin Dong, Zaiwen Wen. *Translating Informal Proofs into Formal Proofs Using a Chain of States*. [(论文)](https://arxiv.org/abs/2512.10317)
- Chenyi Li, Wanli Ma, Zichen Wang, Zaiwen Wen. *SITA: A Framework for Structure-to-Instance Theorem Autoformalization*, AAAI 2026. [(论文)](https://arxiv.org/abs/2511.10356)

### 定理证明检查

- Ziyu Wang, Qiming Dai, Yishan Wu, Zaiwen Wen. *FaithSieve: Fine-Grained Evaluation of Math Proofs with Faithful Formal Evidence*. [(论文)](https://arxiv.org/abs/2608.26310)
- Ziyu Wang, Qiming Dai, Chenyi Li, Zaiwen Wen, *Beyond Formal Correctness: Structure-Aware Evaluation of Informal–Formal Proof Correspondence* 尚未列出公开阅读链接。

### 前提选择

- Zichen Wang, Anjie Dong, Zaiwen Wen. *Tree-Based Premise Selection for Lean4*, NeurIPS 2025. [(论文)](https://neurips.cc/virtual/2025/loc/san-diego/poster/116011)
- Shu Miao, Zichen Wang, Anjie Dong, Yishan Wu, Weixi Zhang, Zaiwen Wen. *Directed Multi-Relational GCNs for Premise Selection*. 尚未列出公开阅读链接。

### 基准测试

- Bowen Yang, Yi Yuan, Chenyi Li, Ziyu Wang, Liangqi Li, Bo Zhang, Zhe Li, Zaiwen Wen. *Construction-Verification: A Benchmark for Applied Mathematics in Lean 4*. [(论文)](https://arxiv.org/abs/2602.01291)
- Wentao Long, Yunfei Zhang, Chenyi Li, Li Zhou, Chumin Sun, Zaiwen Wen. *CAM-Bench: A Benchmark for Computational and Applied Mathematics in Lean*. [(论文)](https://arxiv.org/abs/2605.17255)

## 贡献者

- Chenyi Li，北京大学数学科学学院，中国（`lichenyi@stu.pku.edu.cn`）
- Wanli Ma，北京大学北京国际数学研究中心，中国（`wlma@pku.edu.cn`）
- Zichen Wang，北京大学数学科学学院，中国（`zichenwang25@stu.pku.edu.cn`）
- Ziyu Wang，北京大学数学科学学院，中国（`wangziyu-edu@stu.pku.edu.cn`）
- Zaiwen Wen，北京大学北京国际数学研究中心，中国（`wenzw@pku.edu.cn`）
- Yifan Bai, Anjie Dong, Yunxi Duan, Xinyi Guo, Pengfei Hao, Yuhao Jiang, Gongxun Li, Yantao Li, Wentao Long, Zebo Liu, Zhenxi Liu, Siyuan Ma, Guangxuan Pan, Siyuan Shao, Weiran Shi, Junren Si, Xuran Sun, Xuan Tang, Feiming Wang, Yijie Wang, Zhiyan Wang, Zixi Wang, Suwu Wu, Mingyue Xu, Lurong Yang, Yunfei Zhang, Jian Yu, Changyun Zou

## 引用

如果你使用 ReasBook，请同时引用 M2F 论文和本仓库。

M2F 论文：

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

ReasBook 软件：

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

引用某个具体形式化项目时，还应引用原始书籍或论文，并记录 ReasBook 项目目录、版本分支和完整 commit SHA。例如：`v4.30.0`、`ReasBook/Books/<project>/`，以及 `git rev-parse HEAD` 的输出。本仓库还提供 [`CITATION.cff`](CITATION.cff)，供引用工具和 GitHub 引用界面使用。

## 许可证

ReasBook 使用与 mathlib 一致的 [Apache License 2.0](LICENSE)。除非单个文件另有声明，该许可证适用于 ReasBook 在所有官方分支上的内容，以及由本仓库派生的所有副本和 fork。各 fork 的新增内容和第三方依赖仍受其各自许可证声明约束。
