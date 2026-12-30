/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SweepUniform

/-! A dimension-independent bound for the arithmetic subtotal of the printed procedure. -/
namespace FlatnessBits.PrintedUniform
open WordPrintedLimit (swap_size)
open Conforti96 RationalSweep RationalAdjacent PrintedRun RestoreSize WordPrinted Polynomial
variable {n : ℕ}

theorem identity (B : RationalBasis n) :
    matrixSize (1 : Change n) ≤ 2*B.encodingSize*B.encodingSize := by
  have hw : SweepWidth.Width (1 : Change n) 2 := by
    intro i j
    rw [Matrix.one_apply]
    split <;> decide
  have hn := PrintedLength.dimension B
  refine (SweepWidth.size hw).trans ?_
  rw [show 2*B.encodingSize*B.encodingSize=B.encodingSize*(B.encodingSize*2) by ring]
  gcongr

theorem debit_bound : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (B : RationalBasis n) (U : Change n),
    IsUnit U.det → debit B U ≤ p.eval (B.encodingSize + matrixSize U) := by
  obtain ⟨p,hp⟩ := SweepUniform.certified
  obtain ⟨q,hq⟩ := SingleUniform.adjacent_bound
  refine ⟨p + q.comp (X+p),?_⟩
  intro n B U hu
  have h := hp B U hu
  simp only [debit,eval_add,eval_comp,eval_X]
  exact Nat.add_le_add ((Nat.le_add_right _ _).trans h)
    ((hq B _).trans (evalMono q (Nat.add_le_add (Nat.le_add_right _ _)
      ((Nat.le_add_left _ _).trans h))))

theorem total_bound : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (B : RationalBasis n) (m : ℕ),
    total B m 1 ≤ m * p.eval B.encodingSize := by
  obtain ⟨p,hp⟩ := debit_bound
  obtain ⟨q,hq⟩ := PrintedLength.polynomial
  let w := q + 2*X*X
  refine ⟨p.comp (X+w),?_⟩
  intro n B m
  rw [eval_comp,eval_add,eval_X]
  suffices h : ∀ U : Change n, IsUnit U.det → phi B U ≤ phi B 1 →
      matrixSize U ≤ w.eval B.encodingSize →
      total B m U ≤ m * p.eval (B.encodingSize + w.eval B.encodingSize) by
    exact h 1 (by simp) le_rfl (by simp only [w,eval_add,eval_mul,eval_ofNat,eval_X]; have := identity B; omega)
  induction m with
  | zero => intro U _ _ _; simp [total]
  | succ m ih =>
    intro U hu hu' hs
    rw [total,Nat.succ_mul,add_comm (m * _)]
    refine Nat.add_le_add ((hp B U hu).trans (evalMono p (Nat.add_le_add_left hs _))) ?_
    cases h : pick B (sweep B U n) with
    | none => exact Nat.zero_le _
    | some i =>
      obtain ⟨hv,he,hc⟩ := complete B U hu
      have hv' : phi B (sweep B U n) ≤ phi B 1 := by
        rwa [← invariant B U _ hu hv he]
      obtain ⟨ht,hd⟩ := (PrintedRun.step B U hu i h).progress
      refine ih _ ht (by omega) ?_
      rw [swap_size]
      exact (hq B _ hv hv' hc).trans (by simp [w])

theorem certified : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (B : RationalBasis n),
    WordPrinted.cost B ≤ p.eval B.encodingSize := by
  obtain ⟨p,hp⟩ := total_bound
  let rounds : Polynomial ℕ := 3 * (((X + (X + 4*X)) * X) * X + 1)
  refine ⟨rounds * p,?_⟩
  intro n B
  rw [eval_mul]
  refine (hp B _).trans (Nat.mul_le_mul_right _ ?_)
  have hn := PrintedLength.dimension B
  simp only [rounds,eval_mul,eval_add,eval_ofNat,eval_one,eval_X,PrintedRun.limit]
  gcongr

theorem decreasing {B : RationalBasis n} {U V : Change n} {s : ℕ} (p : Path B U V s) :
    phi B V ≤ phi B U := by
  induction p with
  | start _ => exact le_rfl
  | next r _ ih => have := r.progress.2; omega

theorem execution : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (B : RationalBasis n),
    ∃ V s t, ∃ hv : IsUnit (Matrix.det (V : Change n)),
      WordPrinted.run B = some (V,s,t) ∧ s < limit B ∧
      t + matrixSize V ≤ p.eval B.encodingSize ∧
      basis_reduction_condition_i (B.basisAfterUnimodular V hv) ∧
      Stable (B.basisAfterUnimodular V hv) ∧
      (EuclideanSpace.equiv (Fin n) ℝ).symm ''
        matrix_generated_lattice (B.basisMatrix.map (Rat.castHom ℝ)) =
        Submodule.span ℤ (Set.range (B.basisAfterUnimodular V hv)) := by
  obtain ⟨p,hp⟩ := certified
  obtain ⟨q,hq⟩ := PrintedLength.polynomial
  refine ⟨p+q,?_⟩
  intro n B
  obtain ⟨V,s,hv,he,hl,hs,hf,hspan⟩ := finished B
  obtain ⟨W,hw,_,path,hg,_⟩ := PrintedRun.trace B (limit B) 1 (by simp) he
  have hphi := decreasing path
  rw [invariant B W V hw hv hg] at hphi
  refine ⟨V,s,WordPrinted.cost B,hv,?_,hl,?_,hs,hf,hspan⟩
  · rw [WordPrinted.execution,he]; rfl
  · rw [eval_add]
    exact Nat.add_le_add (hp B) (hq B V hv hphi hs)

end FlatnessBits.PrintedUniform
