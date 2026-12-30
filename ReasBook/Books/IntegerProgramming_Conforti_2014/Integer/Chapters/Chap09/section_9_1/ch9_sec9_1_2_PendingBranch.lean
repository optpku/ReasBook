/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BranchStep
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentReplay

/-! Continue a pending reduction with one certified direction. The original
input need not be compact. The conclusion preserves feasibility even if the
earlier box discarded some points. No method for finding the direction is
assumed in the original exercise. -/
namespace FlatnessBits.PendingBranch
open LiftPath BranchSearch BranchStep Polynomial
open FrontierFinish (region)
variable {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def Covers (rs : List (Residual n)) :=
  region rs ⊆ points A b ∧
  (contains_integral_point (rational_matrix_polyhedron A b) ↔ (region rs).Nonempty)

def Correct (h : ℕ) : BranchStep.Result n → Prop
  | .found z => z ∈ points A b
  | .next rs => Covers A b rs ∧ ∀ v ∈ rs, v.ready ∧ 0 < v.s.n ∧ v.s.n < h

theorem infeasible (h : Covers A b []) :
    ¬ contains_integral_point (rational_matrix_polyhedron A b) := by
  rw [h.2]
  simp [region]

theorem replace {r : Residual n} {rs ts : List (Residual n)}
    (hc : Covers A b (r :: rs)) (he : region ts = r.image) :
    Covers A b (ts ++ rs) := by
  have e : region (ts ++ rs) = region (r :: rs) := by
    calc
      _ = region ts ∪ region rs := by
        ext z
        simp only [region, Set.mem_iUnion, Set.mem_union, List.mem_append]
        grind
      _ = _ := by rw [he]; simp only [region, List.mem_cons, Set.iUnion_iUnion_eq_or_left]
  unfold Covers at *
  rwa [e]

theorem start {r : Residual n} (h : GlobalDescent.Reduced A b (some r)) :
    Covers A b [r] := by
  have he : region [r] = r.image := by simp [region]
  unfold Covers
  rw [he, h.2.2, Residual.image, Set.image_nonempty]
  exact ⟨h.2.1, contains_integral_point_iff⟩

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ)
    (r : Residual n) (t : ℕ),
    DescentInput.run (system U v) = some (⟨n, .pending r⟩, t) →
    ∀ d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b),
    ∃ y u, BranchStep.run r d.1 = some (y, u) ∧ Correct U v r.s.n y ∧
      t + u + BranchStep.payload y ≤
        p.eval (rational_linear_system_encoding_size U v + EncodingSize.integerVector d.1) := by
  obtain ⟨p, hp⟩ := DescentReplay.cost n
  obtain ⟨q, hq⟩ := BranchStep.certified n
  refine ⟨p + q.comp (p + X), ?_⟩
  intro m U v r t ht d
  have hs := DescentInput.valid U v ht
  have hr := hs.2.2.1
  obtain ⟨y, u, hu, hy, bu⟩ := hq r hr.1.1 hs.1 d
  refine ⟨y, u, hu, ?_, ?_⟩
  · cases y with
    | found z => exact hr.2.1 hy
    | next rs =>
      refine ⟨?_, hy.2⟩
      have hi : region rs = r.image := hy.1
      have he : region [r] = r.image := by simp [region]
      have hc := start U v hr
      unfold Covers at *
      rwa [hi, ← he]
  · let s := rational_linear_system_encoding_size U v
    let k := EncodingSize.integerVector d.1
    have ht' : t + r.costSize ≤ p.eval (s + k) :=
      (hp U v (.pending r) t ht).trans (evalMono _ (Nat.le_add_right _ _))
    have hi : BranchStep.input r d.1 ≤ p.eval (s + k) + (s + k) := by
      change r.costSize + k ≤ _
      omega
    rw [eval_add, eval_comp, eval_add, eval_X, Nat.add_assoc]
    exact Nat.add_le_add ((Nat.le_add_right _ _).trans ht') (bu.trans (evalMono _ hi))

end FlatnessBits.PendingBranch
