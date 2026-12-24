/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib.Tactic.Recall
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Proposition_20_58
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Proposition_20_61

namespace SetValuedOperator

/- Remark 20.62: Proposition 20.58 and Proposition 20.61 recover a maximally monotone operator
from the Fitzpatrick contact-set descriptions, giving converses to the canonical
pairing-equality-operator construction of Theorem 20.46. -/
recall Maximal.eq_pairingEqualityOperator_fitzpatrickFunction

/- Companion recall: Proposition 20.61 identifies the recovered operator itself with the
transpose-conjugate pairing-contact owner. -/
recall Maximal.eq_pairingEqualityOperator_conjugateTranspose_fitzpatrickFunction

/- Companion recall: Proposition 20.58 identifies the graph with the Fitzpatrick contact set. -/
recall Maximal.graph_eq_setOf_fitzpatrickFunction_eq_inner

/- Companion recall: Proposition 20.61 identifies the graph with the transpose-conjugate
Fitzpatrick contact set. -/
recall Maximal.graph_eq_setOf_conjugateTranspose_fitzpatrickFunction_eq_inner

end SetValuedOperator
