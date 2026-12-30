/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ConditionBits
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ConditionGap

namespace FlatnessBits.BasisCheck
open Binary BitRoutine Columns Conforti96 BasisConditions Polynomial
open Stream (data)
attribute [local irreducible] ConditionBits.verify PrintedBasisCode.prepare
variable {n : ℕ}

def identityCode (n : ℕ) : CutMatrix.Code n :=
  fun i j => RowArithmetic.constInt ((1 : Change n) i j)

def routine (n : ℕ) := (PrintedBasisCode.prepare n).seq
  (ConditionBits.verify (SharpImage.table n) (identityCode n))

theorem emits (B : RationalBasis n) :
    (routine n).Emits (data B.basisMatrix) [accepted B 1] :=
  chain (PrintedBasisCode.prepared _) (ConditionBits.checked _ _ B 1
    (SharpImage.read _ _) (fun _ _ => RowArithmetic.constant _ _))

theorem specification (B : RationalBasis n) :
    accepted B 1 = true ↔ LegacyReduction.Reduced B.basis := by
  have h := accepted_iff B 1 (by simp)
  rw [ConditionGap.unit_change] at h
  exact h

theorem measured (n : ℕ) : ∃ p : Polynomial ℕ, ∀ B : RationalBasis n,
    ∃ b t, (b = true ↔ LegacyReduction.Reduced B.basis) ∧
      IndexedCode.compute (routine n) (data B.basisMatrix) = some ([b], t) ∧
      1 < t ∧ t ≤ p.eval B.encodingSize ∧
      ∀ k, IndexedCode.evalCode (routine n).code (data B.basisMatrix) k =
        if t ≤ k then some ([b], t) else none := by
  obtain ⟨q,hq⟩ := (routine n).polynomial
  refine ⟨q.comp (14 * X + 5),?_⟩
  intro B
  obtain ⟨t,ht,hl,hb⟩ := IndexedCode.measured (emits B)
  refine ⟨_,t,specification B,ht,hl,hb.trans ?_,?_⟩
  · rw [← hq,eval_comp,eval_add,eval_mul,eval_ofNat,eval_X,eval_ofNat]
    apply evalMono
    have h := Conforti96.Small.charge_bound B
    unfold Conforti96.Small.charge at h
    omega
  · intro k
    rw [IndexedCode.compute,IndexedCode.exact_run] at ht
    rw [IndexedCode.exact_run]
    exact ChapterNineCost.single ht k

def result (B : RationalBasis n) (V : Change n) (hv : IsUnit V.det) : RationalBasis n :=
  ⟨change B.basisMatrix V, by
    rw [change, Matrix.det_mul]
    apply B.nonsingular.mul
    have hd : (V.det : ℚ) = (V.map (Int.castRingHom ℚ)).det := by
      simpa only [RingHom.mapMatrix_apply] using (Int.castRingHom ℚ).map_det V
    rw [← hd]
    exact hv.map (Int.castRingHom ℚ)⟩

theorem same_basis (B : RationalBasis n) (V : Change n) (hv : IsUnit V.det) :
    (result B V hv).basis = B.basisAfterUnimodular V hv := by
  ext j : 1
  rw [RationalBasis.basisAfterUnimodular_apply, RationalBasis.basis,
    EuclideanBasisOfMatrix.apply_eq_col]
  rfl

theorem agreement (B : RationalBasis n) (V : Change n) (hv : IsUnit V.det) :
    accepted (result B V hv) 1 = accepted B V := by
  apply Bool.eq_iff_iff.mpr
  rw [specification, same_basis, accepted_iff B V hv]

theorem reads_output (B : RationalBasis n) (V : Change n) (hv : IsUnit V.det) :
    (routine n).Emits (data (change B.basisMatrix V)) [accepted B V] := by
  rw [← agreement B V hv]
  exact emits (result B V hv)

end FlatnessBits.BasisCheck
