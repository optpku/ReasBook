/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.CubicChain

open scoped BigOperators

/- Definition 4.3.2: for `k ≤ n`, `fk hkn` extends the textbook hard-instance objective
`f_k : ℝ^n → ℝ`; when `0 < k`, it is given by the cubic sum of adjacent-coordinate differences
over the first `k - 1` coordinates, the cubic tail sum from coordinate `k` onward, and the linear
term `-x^{(1)}`, while the degenerate case `k = 0` keeps only the cubic tail term so the owner is
defined for all `k ≤ n`. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_3_2.lean -/
#check (_root_.fk : ∀ {n k : ℕ}, k ≤ n → EuclideanSpace ℝ (Fin n) → ℝ)

/- Expanding `fk` recovers the textbook coordinate formula for the hard-instance objective
`f_k`. -/
#check (_root_.fk_apply : ∀ {n k : ℕ} (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)),
    fk hkn x =
      if hk : 0 < k then
        (1 / 3 : ℝ) *
            ((∑ i : Fin (k - 1),
                |x (Fin.castLE (by omega : (k - 1) + 1 ≤ n) (Fin.castSucc i)) -
                    x (Fin.castLE (by omega : (k - 1) + 1 ≤ n) i.succ)| ^ (3 : ℕ)) +
              |x (Fin.castLE (by omega : (k - 1) + 1 ≤ n) (Fin.last (k - 1)))| ^ (3 : ℕ)) -
          x (Fin.castLE (by omega : (k - 1) + 1 ≤ n) 0) +
          (1 / 3 : ℝ) *
            ∑ i : Fin (n - k),
              |x (Fin.natAdd_castLEEmb (Nat.sub_le n k) i)| ^ (3 : ℕ)
      else
        (1 / 3 : ℝ) * ∑ i : Fin n, |x i| ^ (3 : ℕ))
