/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrintedRun
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.FromReduction
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

open scoped Matrix

-- Domain-style sampling for this refine pass:
-- * primary domain: finite vectors over `ℕ` with the canonical mathlib dot product `⬝ᵥ`
-- * sampled owner declarations: `Matrix.dotProduct` from `Data/Matrix/Mul`,
--   `Matrix.vec3_dotProduct'` and the `![...]` vector notation from
--   `LinearAlgebra/Matrix/Notation`
-- * owner abstraction: the canonical `Fin n → α` vector literal together with `⬝ᵥ`
-- * primitive data: the explicit vectors themselves
-- * derived API: the displayed dot-product identity

/-- Exercise 9.12. The explicit nonnegative integer solution vector
`![32835, 12, 2258]` satisfies
`![243243, 244223, 243334] ⬝ᵥ x = 8539262753`. -/
theorem exercise_9_12_solution_spec :
    (![243243, 244223, 243334] : Fin 3 → ℕ) ⬝ᵥ ![32835, 12, 2258] = 8539262753 := by
  decide

namespace Exercise912
open FlatnessGeometry FlatnessBits Conforti96

/-- Coordinates (q,z). Subtract the first coefficient from the other two.
After division by seven the differences are 140 and 13. -/
def total : ℤ := 8539262753 / 7
def row : Fin 3 → ℤ := ![34749,34889,34762]

theorem normalize (x : Fin 3 → ℤ) :
    (![243243,244223,243334] : Fin 3 → ℤ) ⬝ᵥ x = 8539262753 ↔ row ⬝ᵥ x = total := by
  norm_num [Matrix.vec3_dotProduct,row,total]
  omega

/-- Bézout: 140 = 10·13 + 10, 13 = 10 + 3, 10 = 3·3 + 1.
Put z = x₁+x₂+x₃ and p = total-34749z. The two remaining
coordinates are 4p+13q and -43p-140q. -/
def liftPoint (y : Fin 2 → ℤ) : Fin 3 → ℤ :=
  let p := total - 34749*y 1
  ![y 1 + 39*p + 127*y 0, 4*p + 13*y 0, -43*p - 140*y 0]

def projectPoint (x : Fin 3 → ℤ) : Fin 2 → ℤ :=
  ![-43*x 1-4*x 2, x 0+x 1+x 2]

def completion : Matrix (Fin 3) (Fin 3) ℤ :=
  !![39,127,-1355210;4,13,-138996;-43,-140,1494207]

theorem primitive_completion :
    140 * (4 : ℤ) - 13 * 43 = 1 ∧ IsUnit completion.det ∧
    row ᵥ* completion = ![1,0,0] := by
  refine ⟨by norm_num,?_,?_⟩
  · have h : completion.det = -1 := by
      rw [Matrix.det_fin_three]
      decide
    rw [h]
    exact isUnit_one.neg
  · ext i
    fin_cases i <;> norm_num [Matrix.vecMul,Matrix.vec3_dotProduct,row,completion]

theorem formula (y : Fin 2 → ℤ) :
    completion *ᵥ ![total,y 0,y 1] = liftPoint y := by
  ext i
  fin_cases i <;> norm_num [completion,Matrix.mulVec,Matrix.vec3_dotProduct,liftPoint] <;> ring

theorem coordinates (y : Fin 2 → ℤ) :
    row ⬝ᵥ liftPoint y = total ∧ projectPoint (liftPoint y) = y := by
  constructor
  · simp [row,liftPoint]; ring
  · ext i
    fin_cases i <;> simp [projectPoint,liftPoint] <;> ring

theorem reconstruct {x : Fin 3 → ℤ} (h : row ⬝ᵥ x = total) :
    liftPoint (projectPoint x) = x := by
  rw [Matrix.vec3_dotProduct] at h
  change 34749*x 0 + 34889*x 1 + 34762*x 2 = total at h
  ext i
  fin_cases i <;> simp [projectPoint,liftPoint] <;> linarith

def A : Matrix (Fin 3) (Fin 2) ℚ := !![-127,1355210;-13,138996;140,-1494207]
def rhs : Fin 3 → ℚ := ![39*total,4*total,-43*total]
abbrev region := rational_matrix_polyhedron A rhs

/-- Linear forms from the three nonnegativity inequalities. -/
noncomputable def first (y : Fin 2 → ℝ) := 47575892481 + 127*y 0 - 1355210*y 1
noncomputable def second (y : Fin 2 → ℝ) := 4879578716 + 13*y 0 - 138996*y 1
noncomputable def third (y : Fin 2 → ℝ) := -52455471197 - 140*y 0 + 1494207*y 1

theorem region_iff (y : Fin 2 → ℝ) :
    y ∈ region ↔ 0 ≤ first y ∧ 0 ≤ second y ∧ 0 ≤ third y := by
  rw [mem_polyhedron_le_set_iff]
  norm_num [Pi.le_def,Fin.forall_fin_succ,A,rhs,total,Matrix.mulVec,Matrix.vec2_dotProduct,
    first,second,third]
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

/-- The center is the barycenter of the three intercepts, in (q,z) coordinates. -/
def center : Fin 2 → ℚ :=
  let x := (total : ℚ) / (3 * 34749)
  let y := (total : ℚ) / (3 * 34889)
  let z := (total : ℚ) / (3 * 34762)
  ![-43*y - 4*z, x+y+z]

theorem center_value :
    center = ![-332283451928773/606405709,340924342887585811/9725534760942] := by
  ext i
  fin_cases i <;> norm_num [center,total]

/-- In normalized barycentric coordinates (p,q,r) the displacement maps
to (4(p-q)/5,(3r-1)/2). The factors do not depend on the sought point. -/
def C : Matrix (Fin 2) (Fin 2) ℚ :=
  !![31676528,-337942086768;-73000200,779124356010].map
    (fun v : ℚ => v / (10 * total))

/-- The two rows are computed from the linear parts of the normalized
barycentric coordinates. The rows of A are the negatives of the lift. -/
theorem shape_recipe (j : Fin 2) :
    10 * (total : ℚ) * C 0 j = 8 * (34889 * A 1 j - 34749 * A 0 j) ∧
    10 * (total : ℚ) * C 1 j = -15 * 34762 * A 2 j := by
  rw [show A 2 = ![140,-1494207] from rfl]
  fin_cases j <;> norm_num [C,total,A]

theorem nonsingular : IsUnit C.det := by
  rw [isUnit_iff_ne_zero,Matrix.det_fin_two]
  norm_num [C,total]

def basis : RationalBasis 2 := ⟨innerMatrix C,innerMatrix_nonsingular nonsingular⟩
def V : Change 2 := !![1,10672;0,1]
def U : Change 2 := !![1,-10672;0,1]

theorem inverse : U * V = 1 ∧ V * U = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [U,V,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

open RationalOrthogonal RationalSweep RationalAdjacent

theorem intervals :
    Finset.Iio (0 : Fin 2) = ∅ ∧ Finset.Iio (1 : Fin 2) = {0} := by
  constructor <;> ext i <;> fin_cases i <;> decide

theorem orth0 (M : Change 2) : orth basis M 0 = columns basis M 0 := by
  simp [orth,table,RationalOrthogonal.residual,intervals.1]

theorem probe1 : probe basis V 1 0 = columns basis V 1 := by
  rw [probe,coeff,orth0]
  simp [orth,table,RationalOrthogonal.residual,intervals.1,intervals.2]

theorem coefficient :
    coeff basis 1 1 0 = -24992997702472701/2341875601396 := by
  rw [coeff,orth0]
  norm_num [ratio,columns,basis,Matrix.vec2_dotProduct,Matrix.col,Matrix.mul_apply,
    Matrix.one_apply,Fin.sum_univ_two,innerMatrix,C,total]

theorem sweep_value : sweep basis 1 2 = V := by
  change shear basis 1 1 0 = V
  rw [shear,coefficient]
  have hr : round ((-24992997702472701 : ℚ)/2341875601396) = -10672 := by
    norm_num [round]
  rw [hr,Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [V,Matrix.transvection,Matrix.one_apply,Matrix.single_apply]

theorem changed_columns :
    Columns.change (innerMatrix C) V =
      (!![31676528,109820048;-73000200,66221610] : Matrix (Fin 2) (Fin 2) ℚ).map
        (fun v => 3*v / (10 * total)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Columns.change,innerMatrix,C,V,total,Matrix.mul_apply,Fin.sum_univ_two]

theorem last_longest (i : Fin 2) :
    Columns.square (Columns.change (innerMatrix C) V) i ≤
      Columns.square (Columns.change (innerMatrix C) V) 1 := by
  rw [changed_columns]
  fin_cases i <;> norm_num [Columns.square,Matrix.col,Matrix.vec2_dotProduct,total]

theorem stop : pick basis V = none := by
  change (if bad basis V 0 then some 0 else none) = none
  have h : bad basis V 0 = false := by
    change decide (4 * (probe basis V 1 0 ⬝ᵥ probe basis V 1 0) <
      3 * (orth basis V 0 ⬝ᵥ orth basis V 0)) = false
    rw [probe1,orth0]
    norm_num [columns,basis,Matrix.vec2_dotProduct,Matrix.col,Matrix.mul_apply,
      V,Fin.sum_univ_two,innerMatrix,C,total]
  rw [h]
  rfl

theorem reduction : PrintedRun.loop basis 1 1 = some (V,0) := by
  rw [PrintedRun.loop,sweep_value,stop]

/-- The standard loop budget gives the same first-sweep termination. -/
theorem complete_reduction : PrintedRun.run basis = some (V,0) := by
  have h : PrintedRun.limit basis ≠ 0 := by unfold PrintedRun.limit; positivity
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero h
  unfold PrintedRun.run
  rw [ht,PrintedRun.loop,sweep_value,stop]

theorem product_bound :
    Columns.ProductBound (Columns.change (innerMatrix C) V) := by
  obtain ⟨_,_,hv,_,_,hsmall,hstable⟩ :=
    PrintedRun.trace basis 1 1 (by simp) reduction
  exact Columns.of_printed basis V hv ⟨hsmall,hstable⟩

end Exercise912

namespace Exercise912
open FlatnessGeometry FlatnessBits FlatnessSupport Conforti96

theorem nonnegative (y : Fin 2 → ℤ) :
    Int.cast ∘ y ∈ region ↔ ∀ i, 0 ≤ liftPoint y i := by
  rw [region_iff]
  norm_num [first,second,third,Function.comp_apply,Fin.forall_fin_succ,liftPoint,total]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    norm_cast at h₁ h₂ h₃
    exact ⟨by omega,by omega,by omega⟩
  · rintro ⟨h₁,h₂,h₃⟩
    norm_cast
    exact ⟨by omega,by omega,by omega⟩

/-- Both inclusions in (9.9) with this particular affine map. -/
theorem elimination :
    {x : Fin 3 → ℤ | (![243243,244223,243334] : Fin 3 → ℤ) ⬝ᵥ x = 8539262753 ∧ ∀ i, 0 ≤ x i} =
      liftPoint '' {y : Fin 2 → ℤ | Int.cast ∘ y ∈ region} := by
  ext x
  simp only [Set.mem_setOf_eq,Set.mem_image,normalize,nonnegative]
  constructor
  · rintro ⟨hx,hn⟩
    exact ⟨projectPoint x,by rw [reconstruct hx]; exact hn,reconstruct hx⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨(coordinates y).1,hy⟩

noncomputable def p (y : Fin 2 → ℝ) := 34749 * first y / 1219894679
noncomputable def q (y : Fin 2 → ℝ) := 34889 * second y / 1219894679
noncomputable def r (y : Fin 2 → ℝ) := 34762 * third y / 1219894679
noncomputable def energy (y : Fin 2 → ℝ) :=
  (4 * (p y - q y) / 5)^2 + ((3 * r y - 1) / 2)^2

theorem barycentric (y : Fin 2 → ℝ) : p y + q y + r y = 1 := by
  unfold p q r first second third
  ring

theorem simplex (y : Fin 2 → ℝ) :
    y ∈ region ↔ 0 ≤ p y ∧ 0 ≤ q y ∧ 0 ≤ r y := by
  rw [region_iff]
  unfold p q r
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem outer_eq (y : Fin 2 → ℝ) : y ∈ E C center ↔ energy y ≤ 1 := by
  rw [mem_E, euclideanNorm, EuclideanSpace.norm_eq, Real.sqrt_le_one]
  simp only [Real.norm_eq_abs,sq_abs,Fin.sum_univ_two]
  apply iff_of_eq
  congr 1
  norm_num [energy,p,q,r,first,second,third,C,center_value,total,Matrix.mulVec,Matrix.vec2_dotProduct]
  ring

theorem inner_eq (y : Fin 2 → ℝ) : y ∈ E (innerMatrix C) center ↔ 9 * energy y ≤ 1 := by
  rw [mem_E, euclideanNorm, EuclideanSpace.norm_eq, Real.sqrt_le_one]
  simp only [Real.norm_eq_abs,sq_abs,Fin.sum_univ_two]
  apply iff_of_eq
  congr 1
  norm_num [energy,p,q,r,first,second,third,C,innerMatrix,center_value,total,Matrix.mulVec,Matrix.vec2_dotProduct]
  ring

theorem outer : region ⊆ E C center := by
  intro y hy
  rw [outer_eq,energy]
  obtain ⟨hp,hq,hr⟩ := (simplex y).mp hy
  have hs : r y = 1 - p y - q y := by linarith [barycentric y]
  have he : 0 ≤ (p y + q y)*(11 + 289*r y) :=
    mul_nonneg (add_nonneg hp hq) (by positivity)
  rw [hs] at he ⊢
  nlinarith [mul_nonneg hp hq]

theorem inner : E (innerMatrix C) center ⊆ region := by
  intro y hy
  rw [inner_eq,energy] at hy
  rw [simplex]
  let a := 4 * (p y - q y) / 5
  let b := (3 * r y - 1) / 2
  change 9 * (a^2+b^2) ≤ 1 at hy
  have h₁ : -1/3 ≤ a := by nlinarith [sq_nonneg b,sq_nonneg (a+1/3)]
  have h₂ : a ≤ 1/3 := by nlinarith [sq_nonneg b,sq_nonneg (a-1/3)]
  have h₃ : -1/3 ≤ b := by nlinarith [sq_nonneg a,sq_nonneg (b+1/3)]
  have h₄ : b ≤ 1/3 := by nlinarith [sq_nonneg a,sq_nonneg (b-1/3)]
  unfold a at h₁ h₂
  unfold b at h₃ h₄
  have := barycentric y
  exact ⟨by linarith,by linarith,by linarith⟩

end Exercise912

namespace Exercise912
open FlatnessGeometry FlatnessBits FlatnessSupport Conforti96

theorem full : (interior region).Nonempty := by
  let W := {y : Fin 2 → ℝ | 9 * energy y < 1}
  have ho : IsOpen W := by
    apply isOpen_lt _ continuous_const
    unfold energy p q r first second third
    fun_prop
  have hi : W ⊆ region := fun y hy => inner ((inner_eq y).mpr (le_of_lt hy))
  refine ⟨fun i => (center i : ℝ),interior_maximal hi ho ?_⟩
  norm_num [W,energy,p,q,r,first,second,third,center_value,total]

theorem compact : IsCompact region := by
  apply (compact_E nonsingular).of_isClosed_subset _ outer
  have he : region = {y | 0 ≤ first y ∧ 0 ≤ second y ∧ 0 ≤ third y} :=
    Set.ext region_iff
  rw [he,Set.setOf_and,Set.setOf_and]
  unfold first second third
  exact (isClosed_le continuous_const (by fun_prop)).inter
    ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop)))

/-- The certificate transport used by the existing proof of Theorem 9.10. -/
theorem certificate : ∃ cert : Sum (IntegralPointCertificate region) (FlatDirectionCertificate region),
    encodeAnswer (FromReduction.solve (innerMatrix C) center U V) = encodeCertificate cert :=
  FromReduction.sandwich C center U V nonsingular inverse.1 inverse.2 product_bound inner outer

theorem lambda_value : U.map (Int.castRingHom ℚ) *ᵥ center =
    ![-1821836874649174718183/4862767380471,340924342887585811/9725534760942] := by
  ext i
  fin_cases i <;> norm_num [U,center_value,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail]

theorem nearest : (fun i => round ((U.map (Int.castRingHom ℚ) *ᵥ center) i)) =
    (![-374650221,35055] : Fin 2 → ℤ) := by
  rw [lambda_value]
  ext i
  fin_cases i <;> norm_num [round]

theorem rounded : RoundPoint.point center U V = ![-543261,35055] := by
  rw [RoundPoint.point,nearest]
  ext i
  fin_cases i <;> norm_num [V,Matrix.mulVec,Matrix.vec2_dotProduct]

theorem energy_value :
    PointTest.energy (innerMatrix C) center (RoundPoint.point center U V) =
      28573236116871921 / 148814302785251304100 := by
  rw [rounded]
  norm_num [PointTest.energy,PointTest.row,innerMatrix,C,center_value,total,Fin.sum_univ_two]

theorem accept :
    PointTest.check (innerMatrix C) center (RoundPoint.point center U V) = true := by
  rw [PointTest.check,decide_eq_true_eq,energy_value]
  norm_num

theorem point_branch :
    FromReduction.solve (innerMatrix C) center U V = .inl (RoundPoint.point center U V) := by
  unfold FromReduction.solve
  simp only [accept,if_true]

/-- Invert the unit upper triangular change returned by this single sweep. -/
def undo (M : Change 2) : Change 2 := !![1,-M 0 1;0,1]

theorem undo_value : undo V = U := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [undo,V,U]

def back : Sum (Fin 2 → ℤ) (Fin 2 → ℤ) → Option (Fin 3 → ℤ)
  | .inl y => some (liftPoint y)
  | .inr _ => none

def finish : Option (Change 2 × ℕ) → Option (Fin 3 → ℤ)
  | none => none
  | some (M,_) => back (FromReduction.solve (innerMatrix C) center (undo M) M)

/-- Only the first sweep and the point branch are needed on this input. -/
def execute := finish (PrintedRun.run basis)

theorem finish_value : finish (some (V,0)) = some (liftPoint (RoundPoint.point center U V)) := by
  rw [finish,undo_value,point_branch,back]

theorem execution : execute = some (liftPoint (RoundPoint.point center U V)) :=
  Eq.trans (congrArg finish complete_reduction) finish_value

theorem output : execute = some ![11784,11543,11728] := by
  rw [execution,rounded]
  congr 1

theorem sound {x : Fin 3 → ℤ} (hx : execute = some x) :
    (![243243,244223,243334] : Fin 3 → ℤ) ⬝ᵥ x = 8539262753 ∧ ∀ i, 0 ≤ x i := by
  rw [execution,Option.some.injEq] at hx
  have hy := (PointTest.check_iff _ _ _).mp accept
  have h : x ∈ liftPoint '' {y : Fin 2 → ℤ | Int.cast ∘ y ∈ region} :=
    ⟨_,inner hy,hx⟩
  rw [← elimination] at h
  exact h
end Exercise912

/-- Exercise 9.12, successful execution of the point branch on p. 363. -/
theorem exercise_9_12_lenstra :
    ∃ x : Fin 3 → ℤ, Exercise912.execute = some x ∧
      (![243243,244223,243334] : Fin 3 → ℤ) ⬝ᵥ x = 8539262753 ∧ ∀ i, 0 ≤ x i :=
  ⟨_,Exercise912.output,Exercise912.sound Exercise912.output⟩

open Exercise912 FlatnessGeometry FlatnessBits Conforti96 in
/-- The fixed numerical run, including the hypotheses for the two-dimensional
call, the sandwich, the executed basis change and the successful return. -/
theorem exercise_9_12_verified_run :
    IsUnit completion.det ∧ row ᵥ* completion = ![1,0,0] ∧
    {x : Fin 3 → ℤ | (![243243,244223,243334] : Fin 3 → ℤ) ⬝ᵥ x = 8539262753 ∧ ∀ i, 0 ≤ x i} =
      liftPoint '' {y : Fin 2 → ℤ | Int.cast ∘ y ∈ region} ∧
    (interior region).Nonempty ∧ IsCompact region ∧ IsUnit C.det ∧
    E (innerMatrix C) center ⊆ region ∧ region ⊆ E C center ∧
    PrintedRun.run basis = some (V,0) ∧ U * V = 1 ∧ V * U = 1 ∧
    Columns.ProductBound (Columns.change (innerMatrix C) V) ∧
    FromReduction.solve (innerMatrix C) center U V = .inl ![-543261,35055] ∧
    Exercise912.execute = some ![11784,11543,11728] ∧
    ∀ x ∈ Exercise912.execute, (![243243,244223,243334] : Fin 3 → ℤ) ⬝ᵥ x = 8539262753 ∧ ∀ i, 0 ≤ x i := by
  exact ⟨primitive_completion.2.1,primitive_completion.2.2,elimination,full,compact,nonsingular,
    inner,outer,complete_reduction,inverse.1,inverse.2,product_bound,
    point_branch.trans (congrArg Sum.inl rounded),output,fun _ hx => sound hx⟩
