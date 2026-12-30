/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FieldsPair
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TimedSelect

/-! Charge every recomputation of the current matrix product.
An old word-operation count bounds the encoded size for each active
shear. Its role here is only to majorize the measured trace. -/
namespace FlatnessBits.SweepCharge
open Polynomial Conforti96 RestoreSize RationalOrthogonal

def Bounds (p : Polynomial ℕ) :=
  ∀ {n : ℕ} (B : RationalBasis n) (U : Change n) (j k : Fin n),
    FieldsPair.cost B U j k ColumnWire.trialLimit ≤ p.eval (B.encodingSize + matrixSize U)

theorem exists_bound : ∃ p : Polynomial ℕ, Bounds p := by
  obtain ⟨p,h⟩ := FieldsPair.cost_bound
  exact ⟨p,fun B U j k ↦ h B U j k _⟩

noncomputable def cap (p : Polynomial ℕ) (l s : ℕ) :=
  TimedSelect.cap s + s * p.eval (l+s)

theorem cap_add (p : Polynomial ℕ) (l s t : ℕ) :
    cap p l s + cap p l t ≤ cap p l (s+t) := by
  have ha := TimedSelect.cap_add s t
  have hb := Nat.mul_le_mul_left s (evalMono p (show l+s ≤ l+(s+t) by omega))
  have hc := Nat.mul_le_mul_left t (evalMono p (show l+t ≤ l+(s+t) by omega))
  unfold cap
  rw [Nat.add_mul]
  omega

theorem combine (p : Polynomial ℕ) (l : ℕ) {x y a b : ℕ}
    (hx : x ≤ cap p l a) (hy : y ≤ cap p l b) :
    x+y ≤ cap p l (a+b) := (Nat.add_le_add hx hy).trans (cap_add _ _ _ _)

theorem lift (p q : Polynomial ℕ) : ∃ r : Polynomial ℕ,
    ∀ l t : ℕ, t ≤ q.eval l → cap p l t ≤ r.eval l := by
  obtain ⟨c,hc⟩ := TimedSelect.cap_poly
  refine ⟨c.comp q + q * p.comp (X+q),?_⟩
  intro l t ht
  rw [cap,← hc,eval_add,eval_comp,eval_mul,eval_comp,eval_add,eval_X]
  exact Nat.add_le_add (evalMono c ht) (Nat.mul_le_mul ht (evalMono p (Nat.add_le_add_left ht l)))

theorem cost {n : ℕ} (B : RationalBasis n) (U : Change n) (j k : Fin n)
    (p : Polynomial ℕ) (hp : Bounds p) (s : ℕ) (a : ℤ) (hs : WordBasisColumns.cost B U ≤ s) :
    FieldsPair.cost B U j k ColumnWire.trialLimit + s + TimedSelect.cost U j k a ≤
      cap p B.encodingSize (s + WordShear.cost U j k a) := by
  let t := s + WordShear.cost U j k a
  have hl : matrixSize U ≤ t := ((MatrixCharge.matrix_le U B j).trans hs).trans
    (Nat.le_add_right _ _)
  have ht : 1 ≤ t := by
    have h := MatrixCharge.scalar_le U j k a
    rw [EncodingSize.integer_eq] at h
    unfold t
    omega
  have he := (hp B U j k).trans (evalMono p (Nat.add_le_add_left hl B.encodingSize))
  have hw := he.trans (Nat.le_mul_of_pos_left _ ht)
  have hv := TimedSelect.combined U j k a B hs
  unfold cap
  unfold t at hw
  omega

end FlatnessBits.SweepCharge
