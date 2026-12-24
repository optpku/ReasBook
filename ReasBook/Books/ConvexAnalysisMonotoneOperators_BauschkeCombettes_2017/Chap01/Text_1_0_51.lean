/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib.Topology.Instances.EReal.Lemmas

/-- Text 1.0.51: the extended real line `EReal = [-∞, +∞]`, equipped with its canonical order
topology, is compact. The textbook description by real intervals together with rays at `⊥` and
`⊤` describes this same topology. -/
theorem extendedReal_compactSpace : CompactSpace EReal := inferInstance
