/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalAdjacent

/-! Execute the printed rounds using the original swap-count theorem.
The natural number returned with the matrix counts interchanges only. -/
namespace Conforti96.PrintedRun
open RationalSweep RationalAdjacent InnerProductSpace
variable {n : ℕ} (B : RationalBasis n)

def interchange (V : Change n) (i : Fin (n - 1)) :=
  V * Matrix.swap ℤ (left n i) (right n i)

def loop : ℕ → Change n → Option (Change n × ℕ)
  | 0, _ => none
  | m+1, U =>
    let V := sweep B U n
    match pick B V with
    | none => some (V,0)
    | some i => (loop m (interchange V i)).map fun r ↦ (r.1,r.2+1)

def limit := 3*(((n+(n+4*B.encodingSize))*n)*n+1)

def run := loop B (limit B) 1

theorem step (U : Change n) (hu : IsUnit U.det) (i : Fin (n - 1))
    (h : pick B (sweep B U n) = some i) :
    Round B U (interchange (sweep B U n) i) := by
  obtain ⟨hv,he,hs⟩ := complete B U hu
  exact .swap hu hv he hs (left n i) (right n i) rfl
    ((contrast B _ hv i).mp (selected B _ h))

theorem exhausted (m : ℕ) (U : Change n) (hu : IsUnit U.det) (h : loop B m U = none) :
    ∃ W, Path B U W m := by
  induction m generalizing U with
  | zero => exact ⟨U,.start hu⟩
  | succ m ih =>
    rw [loop] at h
    cases hp : pick B (sweep B U n) with
    | none => simp [hp] at h
    | some i =>
      have r := step B U hu i hp
      obtain ⟨W,hw⟩ := ih _ r.progress.1 (by simpa [hp] using h)
      exact ⟨W,.next r hw⟩

theorem trace (m : ℕ) (U : Change n) (hu : IsUnit U.det) {V : Change n} {s : ℕ}
    (h : loop B m U = some (V, s)) :
    ∃ W, ∃ (hw : IsUnit (Matrix.det (W : Change n))) (hv : IsUnit V.det),
      Path B U W s ∧
      gramSchmidtBasis (B.basisAfterUnimodular W hw) =
        gramSchmidtBasis (B.basisAfterUnimodular V hv) ∧
      basis_reduction_condition_i (B.basisAfterUnimodular V hv) ∧
      Stable (B.basisAfterUnimodular V hv) := by
  induction m generalizing U s with
  | zero => simp [loop] at h
  | succ m ih =>
    rw [loop] at h
    cases hp : pick B (sweep B U n) with
    | none =>
      have he : (sweep B U n,0) = (V,s) := by simpa [hp] using h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      obtain ⟨hv,he',hs⟩ := complete B U hu
      exact ⟨U,hu,hv,.start hu,he',hs,(stable B _ hv).mp hp⟩
    | some i =>
      have r := step B U hu i hp
      cases he : loop B m (interchange (sweep B U n) i) with
      | none => simp [hp,he] at h
      | some a =>
        obtain ⟨X,t⟩ := a
        have e : (X,t+1) = (V,s) := by simpa [hp,he] using h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        obtain ⟨W,hw,hv,p,hgs,hs,hf⟩ := ih _ r.progress.1 he
        exact ⟨W,hw,hv,.next r p,hgs,hs,hf⟩

theorem finished :
    ∃ V s, ∃ hv : IsUnit (Matrix.det (V : Change n)),
      run B = some (V,s) ∧ s < limit B ∧
      basis_reduction_condition_i (B.basisAfterUnimodular V hv) ∧
      Stable (B.basisAfterUnimodular V hv) ∧
      (EuclideanSpace.equiv (Fin n) ℝ).symm ''
        matrix_generated_lattice (B.basisMatrix.map (Rat.castHom ℝ)) =
        Submodule.span ℤ (Set.range (B.basisAfterUnimodular V hv)) := by
  cases h : run B with
  | none =>
    obtain ⟨W,p⟩ := exhausted B (limit B) 1 (by simp) h
    exact (Nat.lt_irrefl _ p.input_bound).elim
  | some r =>
    obtain ⟨V,s⟩ := r
    obtain ⟨W,_,hv,p,_,hs,hf⟩ := trace B (limit B) 1 (by simp) h
    exact ⟨V,s,hv,rfl,p.input_bound,hs,hf,B.basisAfterUnimodular_span V hv⟩

end Conforti96.PrintedRun
