/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Remark_9_175_GroupDeterminant
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Lemma 9.90 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace GroupDeterminant

open Matrix

variable {G : Type u} [CommGroup G] [Fintype G] [DecidableEq G]

private theorem sum_ne_one_add_eq {α : Type*} [One α] [Fintype α] [DecidableEq α] {R : Type*} [AddCommMonoid R] (F : α → R) : (∑ x : {x : α // x ≠ 1}, F x) + F 1 = ∑ x, F x := by
  have h : (∑ x ∈ Finset.univ.erase (1 : α), F x) = ∑ x : {x : α // x ≠ 1}, F x := by
    apply Finset.sum_subtype
    simp
  rw [← h]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ _)

private theorem sum_ne_one_eq_sub {α : Type*} [One α] [Fintype α] [DecidableEq α] (F : α → ℂ) : (∑ x : {x : α // x ≠ 1}, F x) = (∑ x, F x) - F 1 := by
  exact eq_sub_iff_add_eq.mpr (sum_ne_one_add_eq F)

private theorem card_ne_one_add_eq {α : Type*} [One α] [Fintype α] [DecidableEq α] : Fintype.card {x : α // x ≠ 1} + 1 = Fintype.card α := by
  simpa using sum_ne_one_add_eq (fun _ : α => (1 : ℕ))

private theorem card_eq_card_characters : Fintype.card G = Fintype.card (MulChar G ℂ) := by
  classical
  calc
    Fintype.card G = Fintype.card Gˣ := by
      apply Fintype.card_congr
      exact { toFun := fun g => ⟨g, g⁻¹, mul_inv_cancel g, inv_mul_cancel g⟩
              invFun := fun g => g.val
              left_inv := fun _ => rfl
              right_inv := fun g => Units.ext rfl }
    _ = Fintype.card (MulChar G ℂ) := by
      symm
      simp only [← Nat.card_eq_fintype_card]
      exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity G ℂ

omit [Fintype G] [DecidableEq G] in
private theorem one_char_apply (g : G) : (1 : MulChar G ℂ) g = 1 := by
  have hu : IsUnit g := ⟨⟨g, g⁻¹, mul_inv_cancel g, inv_mul_cancel g⟩, rfl⟩
  simp [MulChar.one_apply, hu]

omit [Fintype G] [DecidableEq G] in
private theorem inv_char_apply (χ : MulChar G ℂ) (g : G) : (χ⁻¹) g = χ g⁻¹ := by
  have h : (χ⁻¹) g * χ g = 1 := by
    change (χ⁻¹ * χ) g = 1
    rw [inv_mul_cancel, one_char_apply]
  have h' : χ g * χ g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  calc
    (χ⁻¹) g = (χ⁻¹) g * (χ g * χ g⁻¹) := by rw [h', mul_one]
    _ = χ g⁻¹ := by rw [← mul_assoc, h, one_mul]

omit [DecidableEq G] in
private theorem sum_char_inv_eq_zero (χ : MulChar G ℂ) (hχ : χ ≠ 1) : (∑ g : G, χ g⁻¹) = 0 := by
  calc
    (∑ g : G, χ g⁻¹) = ∑ g : G, χ g := by
      exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun _ => rfl)
    _ = 0 := by
      apply MulChar.sum_eq_zero_of_ne_one
      exact hχ

omit [DecidableEq G] in
private theorem sum_char_mul_inv {ι : Type*} [DecidableEq ι] (c : ι → MulChar G ℂ) (hc : Function.Injective c) (i j : ι) : (∑ g : G, c i g * c j g⁻¹) = if i = j then (Fintype.card G : ℂ) else 0 := by
  classical
  have h : (∑ g : G, c i g * c j g⁻¹) = ∑ g : G, (c i * (c j)⁻¹) g := by
    apply Finset.sum_congr rfl
    intro g _
    rw [← inv_char_apply]
    rfl
  rw [h]
  split_ifs with hij
  · subst j
    rw [mul_inv_cancel]
    simp [one_char_apply]
  · apply MulChar.sum_eq_zero_of_ne_one
    intro he
    exact hij (hc (mul_inv_eq_one.mp he))

omit [DecidableEq G] in
private theorem mul_char_column (f : G → ℂ) (χ : MulChar G ℂ) (s : G) : (∑ t : G, f (s * t⁻¹) * χ t⁻¹) = χ s⁻¹ * coeff f χ := by
  unfold coeff
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft s)) _ _ ?_
  intro t
  change f (s * t⁻¹) * χ t⁻¹ = χ s⁻¹ * (χ (s * t⁻¹) * f (s * t⁻¹))
  have h : χ s⁻¹ * χ s = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [map_mul]
  calc
    f (s * t⁻¹) * χ t⁻¹ = (χ s⁻¹ * χ s) * (χ t⁻¹ * f (s * t⁻¹)) := by rw [h, one_mul, mul_comm]
    _ = _ := by ring

private theorem det_eq_prod_of_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (M A B : Matrix ι ι ℂ) (d : ι → ℂ) (c : ℂ) (hc : c ≠ 0) (hBA : B * A = Matrix.diagonal (fun _ => c)) (hMA : M * A = A * Matrix.diagonal d) : M.det = ∏ i, d i := by
  have h := congrArg Matrix.det hBA
  rw [Matrix.det_mul, Matrix.det_diagonal] at h
  have ha : A.det ≠ 0 := by
    intro he
    rw [he, mul_zero] at h
    exact (Finset.prod_ne_zero_iff.mpr (fun _ _ => hc)) h.symm
  have k := congrArg Matrix.det hMA
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at k
  exact mul_right_cancel₀ ha (k.trans (mul_comm _ _))

private theorem det_one_add_all_ones {ι : Type*} [Fintype ι] [DecidableEq ι] : (1 + Matrix.of (fun _ _ : ι => (1 : ℂ)) : Matrix ι ι ℂ).det = 1 + (Fintype.card ι : ℂ) := by
  letI : Fintype (Fin 1) := Unique.fintype
  let u : ι → ℂ := fun _ => 1
  have he : Matrix.replicateCol (Fin 1) u * Matrix.replicateRow (Fin 1) u = Matrix.of (fun _ _ : ι => (1 : ℂ)) := by
    ext i j
    simp [Matrix.mul_apply, u]
  calc
    _ = (1 + Matrix.replicateCol (Fin 1) u * Matrix.replicateRow (Fin 1) u).det := congrArg
      (fun A : Matrix ι ι ℂ => (1 + A).det) he.symm
    _ = 1 + u ⬝ᵥ u := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) u u
    _ = _ := by simp [dotProduct, u]

theorem det_matrix_eq_prod_coeff (f : G → ℂ) :
    (matrix f).det = ∏ χ : MulChar G ℂ, coeff f χ := by
  classical
  let e : G ≃ MulChar G ℂ := Fintype.equivOfCardEq card_eq_card_characters
  let A : Matrix G G ℂ := Matrix.of fun g i => e i g⁻¹
  let B : Matrix G G ℂ := Matrix.of fun i g => e i g
  have hn : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  refine Eq.trans ?_ (e.prod_comp (coeff f))
  refine det_eq_prod_of_diagonal (matrix f) A B (fun i => coeff f (e i)) (Fintype.card G) hn ?_ ?_
  · ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    exact sum_char_mul_inv e e.injective i j
  · ext s i
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    exact mul_char_column f (e i) s

theorem det_matrix_ne_one_sub_eq_prod_coeff (f : G → ℂ) :
    (Matrix.of (fun σ τ : {x : G // x ≠ 1} ↦ f ((σ : G) * (τ : G)⁻¹) - f σ)).det =
      ∏ χ : {χ : MulChar G ℂ // χ ≠ 1}, coeff f χ := by
  classical
  let I := {x : G // x ≠ 1}
  let C := {χ : MulChar G ℂ // χ ≠ 1}
  have hcard : Fintype.card I = Fintype.card C := by
    apply Nat.add_right_cancel (m := 1)
    change Fintype.card {x : G // x ≠ 1} + 1 = Fintype.card {χ : MulChar G ℂ // χ ≠ 1} + 1
    rw [card_ne_one_add_eq, card_ne_one_add_eq, card_eq_card_characters]
  let e : I ≃ C := Fintype.equivOfCardEq hcard
  let c : I → MulChar G ℂ := fun i => (e i).val
  have hc : Function.Injective c := fun _ _ h => e.injective (Subtype.ext h)
  have hne (i : I) : c i ≠ 1 := (e i).property
  let M : Matrix I I ℂ := Matrix.of fun s t => f ((s : G) * (t : G)⁻¹) - f s
  let A : Matrix I I ℂ := Matrix.of fun g i => c i (g : G)⁻¹
  let B : Matrix I I ℂ := Matrix.of fun i g => c i g - 1
  have hn : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  refine Eq.trans ?_ (e.prod_comp (fun χ : C => coeff f χ.val))
  refine det_eq_prod_of_diagonal M A B (fun i => coeff f (c i)) (Fintype.card G) hn ?_ ?_
  · ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    change (∑ g : {x : G // x ≠ 1}, (c i g - 1) * c j (g : G)⁻¹) = _
    rw [sum_ne_one_eq_sub (fun g : G => (c i g - 1) * c j g⁻¹)]
    simp only [map_one, sub_self, zero_mul, sub_zero, sub_mul, one_mul, Finset.sum_sub_distrib]
    rw [sum_char_mul_inv c hc, sum_char_inv_eq_zero (c j) (hne j), sub_zero]
  · ext s i
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    change (∑ t : {x : G // x ≠ 1}, (f ((s : G) * (t : G)⁻¹) - f s) * c i (t : G)⁻¹) = c i (s : G)⁻¹ * coeff f (c i)
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_ne_one_eq_sub (fun t : G => f ((s : G) * t⁻¹) * c i t⁻¹), sum_ne_one_eq_sub (fun t : G => c i t⁻¹)]
    rw [mul_char_column, sum_char_inv_eq_zero (c i) (hne i)]
    simp only [inv_one, mul_one, map_one]
    ring

theorem det_matrix_ne_one_eq_prod_coeff_of_sum_eq_zero (f : G → ℂ) (hf : ∑ σ, f σ = 0) :
    (Matrix.of (fun σ τ : {x : G // x ≠ 1} ↦ f ((σ : G) * (τ : G)⁻¹))).det =
      (1 / (Fintype.card G : ℂ)) * ∏ χ : {χ : MulChar G ℂ // χ ≠ 1}, coeff f χ := by
  classical
  let I := {x : G // x ≠ 1}
  let M : Matrix I I ℂ := Matrix.of fun s t => f ((s : G) * (t : G)⁻¹)
  let J : Matrix I I ℂ := Matrix.of fun _ _ => 1
  have hn : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hs (s : G) : (∑ t : G, f (s * t⁻¹)) = 0 := by
    refine Eq.trans ?_ hf
    exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft s)) _ _ (fun _ => rfl)
  have hr (s : G) : (∑ t : I, f (s * (t : G)⁻¹)) = -f s := by
    change (∑ t : {x : G // x ≠ 1}, f (s * (t : G)⁻¹)) = -f s
    rw [sum_ne_one_eq_sub (fun t : G => f (s * t⁻¹)), hs]
    simp
  have hm : M * (1 + J) = Matrix.of (fun s t : {x : G // x ≠ 1} => f ((s : G) * (t : G)⁻¹) - f s) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    ext s t
    rw [Matrix.add_apply, Matrix.mul_apply]
    change f ((s : G) * (t : G)⁻¹) + (∑ k : I, f ((s : G) * (k : G)⁻¹) * 1) = f ((s : G) * (t : G)⁻¹) - f s
    simp only [mul_one, hr, sub_eq_add_neg]
  have hd : (1 + J).det = (Fintype.card G : ℂ) := by
    change (1 + Matrix.of (fun _ _ : {x : G // x ≠ 1} => (1 : ℂ)) : Matrix {x : G // x ≠ 1} {x : G // x ≠ 1} ℂ).det = _
    rw [det_one_add_all_ones, add_comm]
    exact_mod_cast (card_ne_one_add_eq (α := G))
  have h := det_matrix_ne_one_sub_eq_prod_coeff f
  rw [← hm, Matrix.det_mul, hd] at h
  change M.det = _
  rw [← h]
  field_simp

end GroupDeterminant
