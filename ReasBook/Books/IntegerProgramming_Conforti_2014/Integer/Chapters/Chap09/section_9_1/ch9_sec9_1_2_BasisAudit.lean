/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BasisCheck

namespace FlatnessBits.BasisAudit
open Binary BitRoutine Columns Conforti96 BasisConditions Polynomial
open Stream (data)
attribute [local irreducible] BasisCheck.routine PrintedBasisCode.routine
variable {n : ℕ}

/-- Read exactly the output tape of the textbook code. The second computation
checks the repository's original pair of conditions. -/
theorem measured : ∃ p : Polynomial ℕ, ∀ d : ℕ, ∃ q : Polynomial ℕ,
    ∀ B : RationalBasis d, ∃ V s t u, ∃ hv : IsUnit (Matrix.det (V : Change d)),
      PrintedRun.run B = some (V, s) ∧
      FlatnessTransference.PrintedReduced (B.basisAfterUnimodular V hv) ∧
      IndexedCode.compute (PrintedBasisCode.routine d p) (data B.basisMatrix) =
        some (data (change B.basisMatrix V), t) ∧
      IndexedCode.compute (BasisCheck.routine d) (data (change B.basisMatrix V)) =
        some ([accepted B V], u) ∧
      (accepted B V = true ↔ LegacyReduction.Reduced (B.basisAfterUnimodular V hv)) ∧
      (accepted B V = false ↔ ∃ i, after B V i < before B V i) ∧
      (data (change B.basisMatrix V)).length < t ∧ 1 < u ∧
      t + u ≤ q.eval B.encodingSize := by
  obtain ⟨p,hp⟩ := PrintedBasisCode.measured
  refine ⟨p,?_⟩
  intro d
  obtain ⟨q,hq⟩ := hp d
  obtain ⟨r,hr⟩ := (BasisCheck.routine d).polynomial
  refine ⟨q + r.comp q,?_⟩
  intro B
  obtain ⟨V,s,t,hv,he,_,hs,_,ht,hl,hb⟩ := hq B
  obtain ⟨u,hu,hm,hg⟩ := IndexedCode.measured (BasisCheck.reads_output B V hv)
  refine ⟨V,s,t,u,hv,he,hs,ht,hu,accepted_iff B V hv,?_,hl,hm,?_⟩
  · have ha := (size_iff B V hv).mpr hs.condition_i
    simp [accepted, ha, adjacentOK]
  · rw [eval_add,eval_comp]
    rw [← hr] at hg
    exact Nat.add_le_add hb (hg.trans (evalMono r (hl.le.trans hb)))

theorem counterexample : ∃ B : RationalBasis 2, ∃ (p : Polynomial ℕ) (t u : ℕ),
    PrintedRun.run B = some (1, 0) ∧
    IndexedCode.compute (PrintedBasisCode.routine 2 p) (data B.basisMatrix) =
      some (data B.basisMatrix, t) ∧
    IndexedCode.compute (BasisCheck.routine 2) (data B.basisMatrix) = some ([false], u) ∧
    FlatnessTransference.PrintedReduced B.basis ∧ ¬ LegacyReduction.Reduced B.basis ∧
    (data B.basisMatrix).length < t ∧ 1 < u := by
  let B := ConditionGap.diagonal 10 9 (by norm_num) (by norm_num)
  obtain ⟨p,hp⟩ := measured
  obtain ⟨q,hq⟩ := hp 2
  obtain ⟨V,s,t,u,hv,he,_,ht,hu,_,_,hl,hm,_⟩ := hq B
  have hc : PrintedRun.run B = some (1, 0) := ConditionGap.concrete.1
  rw [hc] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he.symm)
  have eq : change B.basisMatrix 1 = B.basisMatrix := by
    rw [change, Matrix.map_one _ (by simp) (by simp), mul_one]
  have hf : accepted B 1 = false := ConditionGap.concrete.2.2.2
  rw [eq] at ht hu hl
  rw [hf] at hu
  exact ⟨B,p,t,u,hc,ht,hu,ConditionGap.concrete.2.1,ConditionGap.concrete.2.2.1,hl,hm⟩

end FlatnessBits.BasisAudit
