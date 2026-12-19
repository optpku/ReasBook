/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_35
import ReasLib.Optimization.Duality.SwitchingParameters

open ReasLib.Optimization.Duality

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_36.lean
Definition 6.36 [Chapter6_2.json:79] assigns the ordered pair `(λ₁,k, λ₂,k)` to a sequence
`α_k` on the integers `k ≥ -1`. For even `k`, the pair is `(α_{k-1}, α_k)`.
For odd `k`, the pair is `(α_k, α_{k-1})`. The predecessor, current, and successor
evaluation points are the integer indices `k - 1`, `k`, and `k + 1` in this domain.
-/
#check (_root_.ReasLib.Optimization.Duality.switchingParameters :
  {M : Type u} → (Set.Ici (-1 : ℤ) → M) → ℕ → M × M)

#check (_root_.ReasLib.Optimization.Duality.switchingParameters.currentIndex_mem :
  ∀ k : ℕ, (-1 : ℤ) ≤ (k : ℤ))

#check (_root_.ReasLib.Optimization.Duality.switchingParameters.currentIndex :
  ℕ → Set.Ici (-1 : ℤ))

#check (_root_.ReasLib.Optimization.Duality.switchingParameters.predIndex_mem :
  ∀ k : ℕ, (-1 : ℤ) ≤ (k : ℤ) - 1)

#check (_root_.ReasLib.Optimization.Duality.switchingParameters.predIndex :
  ℕ → Set.Ici (-1 : ℤ))

#check (_root_.ReasLib.Optimization.Duality.switchingParameters.succIndex_mem :
  ∀ k : ℕ, (-1 : ℤ) ≤ (k : ℤ) + 1)

#check (_root_.ReasLib.Optimization.Duality.switchingParameters.succIndex :
  ℕ → Set.Ici (-1 : ℤ))

#check (_root_.ReasLib.Optimization.Duality.switchingParameters.of_even :
  ∀ {M : Type u} (α : Set.Ici (-1 : ℤ) → M) {k : ℕ}, Even k →
    switchingParameters α k =
      (α (switchingParameters.predIndex k), α (switchingParameters.currentIndex k)))

#check (_root_.ReasLib.Optimization.Duality.switchingParameters.of_odd :
  ∀ {M : Type u} (α : Set.Ici (-1 : ℤ) → M) {k : ℕ}, Odd k →
    switchingParameters α k =
      (α (switchingParameters.currentIndex k), α (switchingParameters.predIndex k)))

#check (_root_.ReasLib.Optimization.Duality.switchingParameters.fst_of_even :
  ∀ {M : Type u} (α : Set.Ici (-1 : ℤ) → M) {k : ℕ}, Even k →
    (switchingParameters α k).1 = α (switchingParameters.predIndex k))

#check (_root_.ReasLib.Optimization.Duality.switchingParameters.snd_of_even :
  ∀ {M : Type u} (α : Set.Ici (-1 : ℤ) → M) {k : ℕ}, Even k →
    (switchingParameters α k).2 = α (switchingParameters.currentIndex k))

#check (_root_.ReasLib.Optimization.Duality.switchingParameters.fst_of_odd :
  ∀ {M : Type u} (α : Set.Ici (-1 : ℤ) → M) {k : ℕ}, Odd k →
    (switchingParameters α k).1 = α (switchingParameters.currentIndex k))

#check (_root_.ReasLib.Optimization.Duality.switchingParameters.snd_of_odd :
  ∀ {M : Type u} (α : Set.Ici (-1 : ℤ) → M) {k : ℕ}, Odd k →
    (switchingParameters α k).2 = α (switchingParameters.predIndex k))
