/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LiftPath

/-! Exercise 9.10. Recover a point from the first zero-dimensional residual.
The instruction count covers replay of the substitutions. The list traversal
and dimension tests take place on the host. -/
namespace FlatnessBits.FrontierFinish
open LiftPath Polynomial
open Binary (pathPolynomial eval_pathPolynomial)
variable {n : ℕ}

def amount : List (Residual n) → ℕ
  | [] => 0
  | r :: rs => r.costSize + amount rs

def region (rs : List (Residual n)) : Set (Fin n → ℤ) :=
  ⋃ r ∈ rs, r.image

def run : List (Residual n) → Option (Option (Fin n → ℤ) × ℕ)
  | [] => some (none, 0)
  | r :: rs =>
    if r.s.n = 0 then do
      let w ← r.path.replay 0
      return (some w.point, w.ticks)
    else run rs

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ rs : List (Residual n),
    (∀ r ∈ rs, r.ready) →
    ∃ z t, run rs = some (z, t) ∧
      (match z with
      | none => ∀ r ∈ rs, 0 < r.s.n
      | some x => x ∈ region rs) ∧
      t + z.elim 0 EncodingSize.integerVector ≤ p.eval (amount rs) := by
  refine ⟨pathPolynomial n + C n.factorial * X, ?_⟩
  intro rs h
  induction rs with
  | nil => exact ⟨none, 0, rfl, by simp, Nat.zero_le _⟩
  | cons r rs ih =>
    by_cases he : r.s.n = 0
    · have hz : (0 : Fin r.s.n → ℤ) ∈ BranchSearch.points r.s.A r.s.b := by
        obtain ⟨x, hx⟩ := (h r List.mem_cons_self).2.1.mono interior_subset
        have e : (Int.cast ∘ (0 : Fin r.s.n → ℤ) : Fin r.s.n → ℝ) = x := by
          funext i
          have := i.isLt
          omega
        change Int.cast ∘ (0 : Fin r.s.n → ℤ) ∈ rational_matrix_polyhedron r.s.A r.s.b
        rwa [e]
      obtain ⟨w, hw, hp, hb, hs, _⟩ := r.path.exact 0
      have es : EncodingSize.integerVector (0 : Fin r.s.n → ℤ) = 0 := by
        generalize r.s.n = k at he ⊢
        subst k
        simp [EncodingSize.integerVector]
      rw [es, Nat.add_zero] at hs
      have ha : w.dataSize ≤ amount (r :: rs) := by
        rw [hs, amount, Residual.costSize]
        exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
      refine ⟨some w.point, w.ticks, by simp [run, he, hw], ?_, ?_⟩
      · exact Set.mem_iUnion₂.mpr ⟨r, List.mem_cons_self, 0, hz, hp.symm⟩
      · rw [eval_add, eval_mul, eval_C, eval_X]
        have ht := hb.total
        rw [← eval_pathPolynomial] at ht
        exact Nat.add_le_add (ht.trans (evalMono _ ha)) (hb.size.trans (Nat.mul_le_mul_left _ ha))
    · obtain ⟨z, t, ht, hz, hb⟩ := ih fun v hv ↦ h v (List.mem_cons_of_mem _ hv)
      refine ⟨z, t, by rw [run, if_neg he, ht], ?_,
        hb.trans (evalMono _ (Nat.le_add_left _ _))⟩
      cases z with
      | none =>
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact Nat.pos_of_ne_zero he
        · exact hz v hv
      | some x =>
        obtain ⟨v, hv, hx⟩ := Set.mem_iUnion₂.mp hz
        exact Set.mem_iUnion₂.mpr ⟨v, List.mem_cons_of_mem _ hv, hx⟩

end FlatnessBits.FrontierFinish
