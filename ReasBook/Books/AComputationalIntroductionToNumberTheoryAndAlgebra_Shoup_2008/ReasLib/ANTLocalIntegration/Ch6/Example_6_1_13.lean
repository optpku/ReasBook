/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Group.Int.Units

/-!
# Example 6.1.13: `GL₂(ℤ)` is a non-abelian group

Shoup, Example 6.13 (§6.1): the set of `2 × 2` integer matrices with determinant `±1`, together
with matrix multiplication, is a non-abelian group; it satisfies clauses (i)-(iii) of
Definition 6.1.1 (associativity, identity, inverses) but not clause (iv) (commutativity).

Translation dictionary: the source set is mathlib's unit group
`Matrix.GeneralLinearGroup (Fin 2) ℤ = (Matrix (Fin 2) (Fin 2) ℤ)ˣ`, whose multiplication is the
canonical `Group` structure. The source's determinant condition is recovered by
`glTwoInt_isUnit_iff_det_eq_one_or_neg_one` and `glTwoInt_det_eq_one_or_neg_one`, and
non-abelianity is recorded by the explicit noncommuting pair `rotation` and `shear`.
-/

public section

namespace Matrix.GeneralLinearGroup

-- Example 6.1.13: the carrier is the unit group `GL₂(ℤ)`, and matrix multiplication is the
-- canonical group law, giving clauses (i) associativity, (ii) identity and (iii) inverses of
-- Definition 6.1.1 (`mul_assoc`, `one_mul`/`mul_one`, `mul_inv_cancel`/`inv_mul_cancel`).
#check @Matrix.GeneralLinearGroup
#check (inferInstance : Group (GL (Fin 2) ℤ))
#check (inferInstance : Monoid (GL (Fin 2) ℤ))
#check @Matrix.GeneralLinearGroup.det

/-- Example 6.1.13 (1): a `2 × 2` integer matrix is a unit of the matrix ring if and only if its
determinant is `1` or `-1`; this is the bridge from the source's set description to the units
carrier `GL₂(ℤ)`. -/
theorem glTwoInt_isUnit_iff_det_eq_one_or_neg_one (A : Matrix (Fin 2) (Fin 2) ℤ) :
    IsUnit A ↔ A.det = 1 ∨ A.det = -1 :=
  sorry

/-- Every element of `GL₂(ℤ)`, viewed as an integer matrix, has determinant `1` or `-1`. -/
theorem glTwoInt_det_eq_one_or_neg_one (u : GL (Fin 2) ℤ) :
    (u : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∨ (u : Matrix (Fin 2) (Fin 2) ℤ).det = -1 :=
  sorry

/-- The quarter rotation `!![0, -1; 1, 0]` as an element of `GL₂(ℤ)`, of determinant `1`. -/
noncomputable def rotation : GL (Fin 2) ℤ :=
  mk'' !![0, -1; 1, 0] (by rw [det_fin_two_of]; norm_num)

/-- The underlying matrix of the quarter rotation is `!![0, -1; 1, 0]`. -/
@[simp]
theorem rotation_val : (rotation : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] :=
  sorry

/-- The determinant of the quarter rotation is `1`. -/
theorem rotation_det : rotation.det = 1 :=
  sorry

/-- The unipotent shear `!![1, 1; 0, 1]` as an element of `GL₂(ℤ)`, of determinant `1`. -/
noncomputable def shear : GL (Fin 2) ℤ :=
  mk'' !![1, 1; 0, 1] (by rw [det_fin_two_of]; norm_num)

/-- The underlying matrix of the shear is `!![1, 1; 0, 1]`. -/
@[simp]
theorem shear_val : (shear : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] :=
  sorry

/-- The determinant of the shear is `1`. -/
theorem shear_det : shear.det = 1 :=
  sorry

/-- The quarter rotation and the shear do not commute in `GL₂(ℤ)`. -/
theorem rotation_mul_shear_ne : rotation * shear ≠ shear * rotation :=
  sorry

/-- Example 6.1.13 (2): matrix multiplication on `GL₂(ℤ)` is not commutative, so `GL₂(ℤ)` is not
an abelian group: clause (iv) of Definition 6.1.1 fails, witnessed by `rotation` and `shear`. -/
theorem glTwoInt_not_commutative : ¬ ∀ A B : GL (Fin 2) ℤ, A * B = B * A :=
  sorry

end Matrix.GeneralLinearGroup

end
