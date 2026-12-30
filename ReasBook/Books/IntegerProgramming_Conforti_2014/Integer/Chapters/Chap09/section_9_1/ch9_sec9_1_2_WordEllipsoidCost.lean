/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordEllipsoid

/-! Isolate the arithmetic incurred outside the printed reduction.
The output and all charged instructions refer to the same execution. -/
namespace FlatnessBits.WordEllipsoidCost
open Polynomial Columns FlatnessGeometry WordEllipsoid

theorem determinant (n : ℕ) : ∃ p : Polynomial ℕ, ∀ C : Shape n,
    (regular C).2 ≤ p.eval (rational_matrix_encoding_size C) := by
  obtain ⟨p,hp⟩ := DetExpr.polynomial n
  refine ⟨2*WordPolynomial.limit (p+6),fun C ↦ ?_⟩
  rw [regular_spec,eval_mul,eval_ofNat,WordPolynomial.limit_eval,eval_add,eval_ofNat]
  exact (DetSign.bound _).trans
    (Nat.mul_le_mul_left _ (FractionCost.mono (Nat.add_le_add_right (hp C) _)))

theorem remaining (n : ℕ) : ∃ p : Polynomial ℕ, ∀ (C : Shape n) (a : Fin n → ℚ)
    (hc : IsUnit C.det), ∃ (c : FromReduction.Cert (E C a)) (t : ℕ),
      WordEllipsoid.run C a = some (encodeSharp c,t) ∧ (encodeSharp c).length < t ∧
      t ≤ WordPrinted.cost (⟨C,hc⟩ : RationalBasis n) +
        p.eval (rational_linear_system_encoding_size C a) := by
  obtain ⟨p,hp⟩ := determinant n
  obtain ⟨q,hq⟩ := WordSingleChange.correct n
  refine ⟨p+q,?_⟩
  intro C a hc
  let B : RationalBasis n := ⟨C,hc⟩
  obtain ⟨V,s,hs,_,ha⟩ := WordPrinted.certified B
  obtain ⟨u,hu,hb⟩ := hq C a V ha
  obtain ⟨c,t,ht,hl⟩ := WordEllipsoid.certified C a hc
  refine ⟨c,t,ht,hl,?_⟩
  have h : (regular C).1 = true := by simp [regular_spec,isUnit_iff_ne_zero.mp hc]
  have he : WordEllipsoid.run C a = some (encodeAnswer (FromReduction.solve C a V⁻¹ V),
      (regular C).2+(WordPrinted.cost B+u)) := by
    rw [WordEllipsoid.run,dif_pos h]
    change (do
      let (z,v) ← solve B a
      pure (z,(regular C).2+v) : Option (Bits × ℕ)) = _
    have hu' : WordSingleChange.run B.basisMatrix a V =
        some (encodeAnswer (FromReduction.solve C a V⁻¹ V),u) := hu
    simp [solve,hs,hu']
  have et := (Prod.mk.inj (Option.some.inj (ht.symm.trans he))).2
  rw [et,eval_add,add_left_comm]
  exact Nat.add_le_add_left (Nat.add_le_add
    ((hp C).trans (evalMono p (Nat.le_add_right _ _))) hb) _

end FlatnessBits.WordEllipsoidCost
