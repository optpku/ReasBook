/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap06.section_6_5.ch6_sec6_5_exercise_6_5.Tableau

namespace Exercise65
open scoped Matrix
noncomputable section
variable {B N : Type} [Fintype B] [DecidableEq B] [Fintype N]

private theorem clear {ι : Type} [Fintype ι] (f : ι → ℚ) :
    ∃ L : ℕ, 0 < L ∧ ∃ g : ι → ℤ, ∀ i, (g i : ℚ) = (L : ℚ) * f i := by
  let L := ∏ i, (f i).den
  refine ⟨L,Finset.prod_pos fun i _ => (f i).den_pos,?_⟩
  have h (i) : ∃ x : ℤ, (x : ℚ) = (L : ℚ) * f i := by
    obtain ⟨m,hm⟩ := Finset.dvd_prod_of_mem (fun i => (f i).den) (Finset.mem_univ i)
    change L = _ at hm
    refine ⟨(m:ℤ)*(f i).num,?_⟩
    rw [hm]
    push_cast
    conv => rhs; rhs; rw [← Rat.num_div_den (f i)]
    have ne : ((f i).den : ℚ) ≠ 0 := by exact_mod_cast (f i).den_nz
    field_simp
  choose g hg using h
  exact ⟨g,hg⟩

/-- A single positive scale clears the rational *input*, with no change
of objective, solution set or tableau. The determinant changes by L^m. -/
theorem scale_rational (A : Matrix B B ℚ) (C : Matrix B N ℚ) (b : B → ℚ)
    (c : B → ℝ) (d : N → ℝ) (hd : A.det ≠ 0) :
    ∃ (L : ℕ) (P : Program B N), 0 < L ∧
      P.A.map (Int.castRingHom ℚ) = (L:ℚ) • A ∧
      P.C.map (Int.castRingHom ℚ) = (L:ℚ) • C ∧
      (fun i => (P.b i : ℚ)) = (L:ℚ) • b ∧
      P.c = c ∧ P.d = d ∧
      (P.A.det : ℚ) = (L:ℚ)^Fintype.card B * A.det ∧ P.A.det ≠ 0 ∧
      P.coeff = A⁻¹ * C ∧ P.rhs = A⁻¹ *ᵥ b ∧
      ∀ z y, Feasible P.A P.C P.b z y ↔
        0 ≤ y ∧ A *ᵥ (fun i => (z i : ℚ)) + C *ᵥ (fun j => (y j : ℚ)) = b := by
  classical
  let f : B × (B ⊕ N ⊕ Unit) → ℚ :=
    fun v => Sum.elim (A v.1) (Sum.elim (C v.1) (fun _ => b v.1)) v.2
  obtain ⟨L,pos,g,hg⟩ := clear f
  let P : Program B N :=
    ⟨Matrix.of fun i j => g (i,.inl j), Matrix.of fun i j => g (i,.inr (.inl j)),
      fun i => g (i,.inr (.inr ())), c,d⟩
  have ea : P.A.map (Int.castRingHom ℚ) = (L:ℚ) • A := by
    ext i j; exact hg (i,.inl j)
  have ec : P.C.map (Int.castRingHom ℚ) = (L:ℚ) • C := by
    ext i j; exact hg (i,.inr (.inl j))
  have eb : (fun i => (P.b i : ℚ)) = (L:ℚ) • b := by
    funext i; exact hg (i,.inr (.inr ()))
  have ne : (L:ℚ) ≠ 0 := by positivity
  have det : (P.A.det : ℚ) = (L:ℚ)^Fintype.card B * A.det := by
    have e : (P.A.det : ℚ) = (P.A.map (Int.castRingHom ℚ)).det :=
      (Int.castRingHom ℚ).map_det P.A
    rw [e,ea,Matrix.det_smul]
  have hd' : P.A.det ≠ 0 := by
    exact_mod_cast (show (P.A.det : ℚ) ≠ 0 by
      rw [det]; exact mul_ne_zero (pow_ne_zero _ ne) hd)
  letI := invertibleOfNonzero ne
  have inv := Matrix.inv_smul A (L:ℚ) (isUnit_iff_ne_zero.mpr hd)
  refine ⟨L,P,pos,ea,ec,eb,rfl,rfl,det,hd',?_,?_,?_⟩
  · rw [Program.coeff,ea,ec,inv,Matrix.smul_mul,Matrix.mul_smul,smul_smul,invOf_mul_self,one_smul]
  · rw [Program.rhs,ea,eb,inv,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,invOf_mul_self,one_smul]
  intro z y
  let Z := fun i => (z i : ℚ)
  let Y := fun j => (y j : ℚ)
  have cast : (P.A.map (Int.castRingHom ℚ)) *ᵥ Z +
      (P.C.map (Int.castRingHom ℚ)) *ᵥ Y = (fun i => (P.b i : ℚ)) ↔
      P.A *ᵥ z + P.C *ᵥ y = P.b := by
    simp only [funext_iff,Pi.add_apply,Matrix.mulVec,dotProduct,Z,Y,
      Matrix.map_apply,Int.coe_castRingHom]
    norm_cast
  rw [Feasible,← cast,ea,ec,eb,Matrix.smul_mulVec,Matrix.smul_mulVec,← smul_add]
  exact and_congr_right fun _ => smul_right_injective _ ne |>.eq_iff
end
end Exercise65
