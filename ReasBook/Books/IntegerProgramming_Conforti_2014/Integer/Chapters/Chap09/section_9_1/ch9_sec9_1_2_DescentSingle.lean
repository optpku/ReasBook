/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentJobs

namespace FlatnessBits.DescentSingle
open BranchSearch Binary LayerSlices DescentJobs
variable {m n : ℕ} (d : Fin (n+1) → ℤ) (l : ℚ)

/-- A fixed row and a general cut with equal endpoints retain the same
levels, including the case of a nonintegral or indivisible level. -/
theorem levels :
    allowed (makeCut d l l) (makeCut d l l).levels = (FixedLayer.level d l).toList := by
  let c := makeCut d l l
  let js := allowed c c.levels
  have hn : js.Nodup := (LayerSlices.nodup c).filter _
  have mem (j : ℤ) : j ∈ js ↔ FixedLayer.level d l = some j := by
    rw [FixedLayer.level_spec]
    simp only [js,allowed,List.mem_filter,decide_eq_true_eq]
    rfl
  change js = _
  cases e : FixedLayer.level d l with
  | none =>
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    rw [mem,e] at hk
    contradiction
  | some j =>
    have h : j ∈ js := (mem j).mpr e
    have eq (k : ℤ) (hk : k ∈ js) : j = k := Option.some.inj (e.symm.trans ((mem k).mp hk))
    generalize js = ys at h hn eq ⊢
    cases ys with
    | nil => contradiction
    | cons a ys =>
      have ha := eq a List.mem_cons_self
      subst a
      have ht : ys = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro k hk
        obtain rfl := eq k (List.mem_cons_of_mem _ hk)
        exact (List.nodup_cons.mp hn).1 hk
      rw [ht]; rfl

theorem jobs_eq (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (he : Projection.extrema A b d = some (l,l)) :
    jobs A b d = (FixedLayer.level d l).toList.flatMap (frame ∘ job (makeCut d l l) A b) := by
  simp only [jobs, he, levels]

end FlatnessBits.DescentSingle
