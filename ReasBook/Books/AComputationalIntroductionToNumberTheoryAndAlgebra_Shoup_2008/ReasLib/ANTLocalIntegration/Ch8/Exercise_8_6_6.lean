/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_6_6_Esymm
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic

/-!
# Maximizing the elementary symmetric sums on the probability simplex (Exercise 8.6.6)

Let `α : ι → ℝ` be non-negative and sum to `1` on a finite index set `ι` of size `m` (the source's
`S = {1, …, m}`), and for `n : ℕ` let `Pₙ(α) = ∑_{T ∈ S⁽ⁿ⁾} ∏_{t ∈ T} α_t` be the `n`-th elementary
symmetric sum of the `α`-family, realized here by `Finset.esymmSum univ α n`.

The exercise (source numbering Exercise 8.39) asks to show that `Pₙ` is *maximized* at the uniform
point `α ≡ 1/m`. The reusable owner `Finset.esymmSum` and the transfer vector `Finset.smooth` live
in `Ch8.Exercise_8_6_6_Esymm`; this file records the source-facing content:

* `esymmSum_smooth` — the hint: transferring mass from a larger entry to a smaller one does not
  decrease `Pₙ`;
* `esymmSum_le_uniform` — the bound `Pₙ(α) ≤ C(m, n) * (1/m)ⁿ`;
* `esymmSum_eq_uniform_iff` — the equality case, `Pₙ(α)` attains the bound iff `α` is uniform;
* `esymmSum_uniform` — the value at the uniform point, tying the bound to concrete data.
-/

open Function

public section

universe u

namespace Finset

variable {ι : Type u}

/-- Exercise 8.6.6 (1) (the hint): if `α s < α t` with `s ≠ t`, then for every
`ε ∈ [0, α t − α s]`, replacing the pair `(α s, α t)` by `(α s + ε, α t − ε)` — i.e. passing
from `α` to the transfer vector `Finset.smooth α s t ε` — does not decrease
`Pₙ(α) = Finset.esymmSum univ α n`. -/
theorem esymmSum_smooth [Fintype ι] [DecidableEq ι] {α : ι → ℝ} {s t : ι} (hst : α s < α t)
    (hne : s ≠ t) (hα : ∀ i, 0 ≤ α i) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ α t - α s) (n : ℕ) :
    esymmSum univ α n ≤ esymmSum univ (Finset.smooth α s t ε) n :=
  sorry

/-- Exercise 8.6.6 (2): for non-negative `α : ι → ℝ` on a finite index set of size `m = Fintype.card ι`
with `∑ i, α i = 1`, the `n`-th elementary symmetric sum `Pₙ(α) = Finset.esymmSum univ α n` is
bounded by its value at the uniform point `α ≡ 1/m`, namely `C(m, n) * (1/m)ⁿ`. -/
theorem esymmSum_le_uniform [Fintype ι] {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) (hm : 0 < Fintype.card ι) (n : ℕ) :
    esymmSum univ α n ≤ (Nat.choose (Fintype.card ι) n : ℝ) * (Fintype.card ι : ℝ)⁻¹ ^ n :=
  sorry

/-- Exercise 8.6.6 (3): for `1 ≤ n ≤ m` and non-negative `α : ι → ℝ` on a finite index set of size
`m = Fintype.card ι` with `∑ i, α i = 1`, `Pₙ(α) = Finset.esymmSum univ α n` attains the uniform
maximum `C(m, n) * (1/m)ⁿ` if and only if `α` is the uniform distribution `α ≡ 1/m`. -/
theorem esymmSum_eq_uniform_iff [Fintype ι] {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) (hm : 0 < Fintype.card ι) {n : ℕ} (hn : 2 ≤ n)
    (hnm : n ≤ Fintype.card ι) :
    esymmSum univ α n = (Nat.choose (Fintype.card ι) n : ℝ) * (Fintype.card ι : ℝ)⁻¹ ^ n ↔
      ∀ i, α i = (Fintype.card ι : ℝ)⁻¹ :=
  sorry

/-- Exercise 8.6.6 (4): the value of `Pₙ = Finset.esymmSum univ α n` at the uniform point
`α ≡ 1/m` on a finite index set of size `m = Fintype.card ι` is exactly the uniform maximum
`C(m, n) * (1/m)ⁿ`; this ties the right-hand side of `esymmSum_le_uniform` to concrete data. -/
theorem esymmSum_uniform [Fintype ι] (hm : 0 < Fintype.card ι) (n : ℕ) :
    esymmSum univ (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) n =
      (Nat.choose (Fintype.card ι) n : ℝ) * (Fintype.card ι : ℝ)⁻¹ ^ n :=
  sorry

end Finset
