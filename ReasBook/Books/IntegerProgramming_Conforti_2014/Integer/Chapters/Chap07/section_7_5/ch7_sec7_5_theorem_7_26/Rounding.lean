/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.QueryCount

/-! Finite precision central cuts. Round *below* the matrix used in the
determinant estimate. Reserve part of its dilation for center and matrix errors. -/
namespace EllipsoidCut.Grid
open Matrix
open scoped Matrix
variable {n : ℕ}

lemma norm_nonneg (v : V n) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma form_nonneg {Q : M n} (h : Q.PosDef) (v : V n) : 0 ≤ v ⬝ᵥ Q *ᵥ v := by
  simpa using h.posSemidef.dotProduct_mulVec_nonneg v

private lemma det_one_add {A : M n} (h : A.PosSemidef) : 1 ≤ (1 + A).det := by
  have hp := PosDef.one.add_posSemidef h
  let H := hp.isHermitian
  rw [H.det_eq_prod_eigenvalues]
  refine Finset.one_le_prod fun i _ => ?_
  let v : V n := ⇑(H.eigenvectorBasis i)
  have he : v ⬝ᵥ (1+A) *ᵥ v = H.eigenvalues i := by
    simpa [v,H] using (H.eigenvalues_eq i).symm
  have hu : v ⬝ᵥ v = 1 := by
    have hv : (1+A) *ᵥ v = H.eigenvalues i • v := H.mulVec_eigenvectorBasis i
    rw [hv,dotProduct_smul,smul_eq_mul] at he
    exact mul_left_cancel₀ (hp.eigenvalues_pos i).ne' (he.trans (mul_one _).symm)
  have hq : 0 ≤ v ⬝ᵥ A *ᵥ v := by simpa using h.dotProduct_mulVec_nonneg v
  simpa [← he,add_mulVec,one_mulVec,dotProduct_add,hu] using hq

open scoped MatrixOrder in
theorem det_mono {A B : M n} (ha : A.PosDef) (hd : (B-A).PosSemidef) :
    A.det ≤ B.det := by
  let S := CFC.sqrt A
  have hs : S * S = A := CFC.sqrt_mul_sqrt_self _ ha.posSemidef.nonneg
  have hu : IsUnit S.det := by
    have he := congrArg Matrix.det hs
    rw [det_mul] at he
    exact isUnit_iff_ne_zero.mpr fun h => ha.det_pos.ne' (by rw [← he,h,zero_mul])
  have hh : S.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hp := hd.conjTranspose_mul_mul_same S⁻¹
  rw [hh.inv.eq] at hp
  have h : B = S * (1 + S⁻¹ * (B-A) * S⁻¹) * S := by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hs,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,mul_nonsing_inv S hu,Matrix.one_mul,Matrix.mul_assoc,
      nonsing_inv_mul S hu,Matrix.mul_one,add_sub_cancel]
  calc
    _ ≤ A.det * (1 + S⁻¹ * (B-A) * S⁻¹).det :=
      le_mul_of_one_le_right ha.det_pos.le (det_one_add hp)
    _ = B.det := by
      conv_rhs => rw [h,det_mul,det_mul]
      conv_lhs => lhs; rw [← hs,det_mul]
      ring

lemma cauchy {Q : M n} (hp : Q.PosDef) (v a : V n) :
    (v ⬝ᵥ Q *ᵥ a)^2 ≤ (v ⬝ᵥ Q *ᵥ v) * (a ⬝ᵥ Q *ᵥ a) := by
  by_cases ha : a = 0
  · simp [ha]
  have hs := positive hp ha
  have hm : a ⬝ᵥ Q *ᵥ v = v ⬝ᵥ Q *ᵥ a := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (symmetry hp).eq, dotProduct_comm]
  have h := form_nonneg hp ((a ⬝ᵥ Q *ᵥ a) • v - (v ⬝ᵥ Q *ᵥ a) • a)
  simp only [sub_dotProduct,smul_dotProduct,mulVec_sub,mulVec_smul,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,hm] at h
  apply le_of_mul_le_mul_left _ hs
  linarith only [h]

noncomputable def baseForm (Q : M n) (a v : V n) :=
  v ⬝ᵥ (shape (n:ℝ) 0 Q a) *ᵥ v

lemma form_scale (Q : M n) (a v : V n) (e : ℝ) :
    v ⬝ᵥ (shape (n:ℝ) e Q a) *ᵥ v = (1+e)^2 * baseForm Q a v := by
  simp [baseForm,shape_form]

lemma base_bounds (hn : 1 < n) {Q : M n} (hp : Q.PosDef) {a : V n} (ha : a ≠ 0)
    (v : V n) :
    (v ⬝ᵥ Q *ᵥ v)/4 ≤ baseForm Q a v ∧ baseForm Q a v ≤ 2*(v ⬝ᵥ Q *ᵥ v) := by
  have hd : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ)^2-1 := by nlinarith
  have h1 : (1:ℝ) ≤ (n:ℝ)^2 / ((n:ℝ)^2-1) := by rw [le_div_iff₀ h0]; linarith
  have h2 : (n:ℝ)^2 / ((n:ℝ)^2-1) ≤ 2 := by rw [div_le_iff₀ h0]; nlinarith
  have h3 : 2/((n:ℝ)+1) ≤ 3/4 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hs := positive hp ha
  have h4 := (div_le_iff₀ hs).mpr (cauchy hp v a)
  have hv := form_nonneg hp v
  have h5 := mul_le_mul h3 h4 (by positivity) (by norm_num)
  simp only [baseForm,shape_form,add_zero,one_pow,one_mul]
  constructor
  · convert mul_le_mul h1 (show (v ⬝ᵥ Q *ᵥ v)/4 ≤ _ from
      (show (v ⬝ᵥ Q *ᵥ v)/4 ≤ v ⬝ᵥ Q *ᵥ v - 2/((n:ℝ)+1)*
        ((v ⬝ᵥ Q *ᵥ a)^2/(a ⬝ᵥ Q *ᵥ a)) by linarith)) (by positivity) (by positivity) using 1
    ring
  · exact mul_le_mul_of_nonneg_right h2 hv |>.trans' (mul_le_mul_of_nonneg_left
      (sub_le_self _ (by positivity)) (by positivity))

/-- Truncation with a common denominator, also for negative coordinates. -/
def quant (D : ℕ) (x : ℚ) : ℚ := (⌊x * D⌋ : ℤ) / (D:ℚ)

lemma quant_err {D : ℕ} (hd : 0 < D) (x : ℚ) :
    |(quant D x : ℝ) - (x:ℝ)| ≤ 1 / (D:ℝ) := by
  have h : |quant D x - x| ≤ 1 / (D:ℚ) := by
    rw [quant,abs_le]
    constructor
    · rw [← neg_div,le_sub_iff_add_le,div_add' _ _ _ (by positivity),div_le_div_iff_of_pos_right (by positivity)]
      linarith [Int.lt_floor_add_one (x * D)]
    · rw [sub_le_iff_le_add,div_add' _ _ _ (by positivity),div_le_div_iff_of_pos_right (by positivity)]
      linarith [Int.floor_le (x * D)]
  have hh := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hh
  exact hh

lemma projection_bound {D : ℕ} (hd : 0 < D) (x : Vec n) (v : V n) :
    |v ⬝ᵥ (FixedQuery.realVec (quant D ∘ x) - FixedQuery.realVec x)| ≤
      (∑ i, |v i|) * (1/(D:ℝ)) := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (quant_err hd (x i)) (abs_nonneg _)

lemma sum_abs_sq (v : V n) : (∑ i, |v i|)^2 ≤ n * (v ⬝ᵥ v) := by
  simpa [dotProduct,pow_two,← abs_mul,abs_mul_self] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) (fun i => |v i|)

def rounded (D : ℕ) (Q : Mat n ℚ) := Q.map (quant D) - ((n:ℚ)/D) • (1 : Mat n ℚ)

lemma rounded_bounds {D : ℕ} (hd : 0 < D) (Q : Mat n ℚ) (v : V n) :
    v ⬝ᵥ realMat Q *ᵥ v - 2*((n:ℝ)/D)*(v ⬝ᵥ v) ≤ v ⬝ᵥ realMat (rounded D Q) *ᵥ v ∧
    v ⬝ᵥ realMat (rounded D Q) *ᵥ v ≤ v ⬝ᵥ realMat Q *ᵥ v := by
  let E := realMat (Q.map (quant D)) - realMat Q
  have h : |v ⬝ᵥ E *ᵥ v| ≤ (n:ℝ)/D*(v ⬝ᵥ v) := by
    calc
      _ ≤ (∑ i, |v i|) * ((∑ i, |v i|) * (1/(D:ℝ))) := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        change |E i ⬝ᵥ v| ≤ _
        rw [dotProduct_comm]
        exact projection_bound hd (Q i) v
      _ = (∑ i, |v i|)^2 * (1/(D:ℝ)) := by ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_right (sum_abs_sq v) (show 0 ≤ 1/(D:ℝ) by positivity) using 1
        ring
  have he : realMat (rounded D Q) = realMat (Q.map (quant D)) - ((n:ℝ)/D) • (1 : M n) := by
    ext i j
    by_cases hij : i = j <;> simp [rounded,realMat,hij]
  rw [he,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  unfold E at h
  rw [sub_mulVec,dotProduct_sub,abs_le] at h
  constructor <;> linarith only [h.1,h.2]

end EllipsoidCut.Grid

namespace EllipsoidCut.Grid
open Matrix
open scoped Matrix
variable {n : ℕ}

/-- After t cuts, all principal squared radii are at least 4⁻ᵗ. -/
noncomputable def lower (t : ℕ) : ℝ := ((4:ℝ)^t)⁻¹

def mesh (n t : ℕ) := 4 * n * precision n * 4^(t+1)

def next (t : ℕ) (E : State n) (a : Vec n) : State n :=
  let D := mesh n t
  let r := normalization (4 * precision n) (a ⬝ᵥ E.Q *ᵥ a)
  State.store ⟨quant D ∘ center n r E.c E.Q a,
    rounded D (shape n (1/(precision n:ℚ)) E.Q a)⟩

def Floor (t : ℕ) (Q : M n) := ∀ v, lower t * (v ⬝ᵥ v) ≤ v ⬝ᵥ Q *ᵥ v

lemma mesh_pos (hn : 1 < n) (t : ℕ) : 0 < mesh n t := by
  unfold mesh precision
  positivity

lemma mesh_eq (hn : 1 < n) (t : ℕ) :
    (n:ℝ)/mesh n t = 1/(4*(precision n:ℝ)) * lower (t+1) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hp : 0 < precision n := by unfold precision; positivity
  unfold mesh lower
  push_cast
  field_simp

private lemma center_err (hn : 1 < n) (t : ℕ) (c : Vec n) (v : V n)
    {F : ℝ} (hf : lower (t+1) * (v ⬝ᵥ v) ≤ F) :
    |v ⬝ᵥ (FixedQuery.realVec (quant (mesh n t) ∘ c) - FixedQuery.realVec c)| ≤
      1/(4*(precision n:ℝ)) * Real.sqrt F := by
  have hv := norm_nonneg v
  have hl : 0 ≤ lower (t+1) := by unfold lower; positivity
  have hu : lower (t+1) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hF := (mul_nonneg hl hv).trans hf
  have hh := mul_le_of_le_one_left hF hu
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn.le
  refine (projection_bound (mesh_pos hn t) c v).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hF]
  calc
    _ ≤ ((n:ℝ)^2 * (v ⬝ᵥ v)) * (1/(mesh n t:ℝ))^2 :=
      mul_le_mul_of_nonneg_right ((sum_abs_sq v).trans (mul_le_mul_of_nonneg_right
        (by nlinarith only [hn1]) hv)) (sq_nonneg _)
    _ = ((n:ℝ)/mesh n t)^2 * (v ⬝ᵥ v) := by ring
    _ = (1/(4*(precision n:ℝ)))^2 * (lower (t+1) * (lower (t+1) * (v ⬝ᵥ v))) := by
      rw [mesh_eq hn]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hf hl).trans hh) (sq_nonneg _)

private lemma absorb {F p z w R : ℝ} (hp : 0 ≤ p) (hF : 0 ≤ F)
    (hz : z^2 ≤ (1+p)^2 * F) (hw : |w| ≤ p * Real.sqrt F)
    (hr : (1+4*p)^2 * F - 2*p*F ≤ R) : (z-w)^2 ≤ R := by
  have hz' : |z| ≤ (1+p) * Real.sqrt F := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [sq_abs,mul_pow,Real.sq_sqrt hF]
  have h := pow_le_pow_left₀ (abs_nonneg _) ((abs_sub z w).trans (add_le_add hz' hw)) 2
  rw [sq_abs,← add_mul,mul_pow,Real.sq_sqrt hF] at h
  linarith only [h,hr,mul_nonneg hp hF,mul_nonneg (sq_nonneg p) hF]

private lemma sym_rounded {D : ℕ} {Q : Mat n ℚ} (hp : (realMat Q).PosDef) :
    (realMat (rounded D Q)).IsHermitian := by
  rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  have he : Q j i = Q i j := by
    have h := congrFun (congrFun (symmetry hp).eq i) j
    simpa [realMat] using h
  by_cases hij : i = j
  · subst i; simp
  · simp [realMat,rounded,he,hij,Ne.symm hij]

/-- Rounding the center and the matrix simultaneously preserves a full
central cut. The upper matrix retains the original determinant estimate. -/
theorem next_spec (hn : 1 < n) (t : ℕ) (E : State n) (hp : (realMat E.Q).PosDef)
    (hl : Floor t (realMat E.Q)) {a : Vec n} (ha : a ≠ 0) :
    (realMat (next t E a).Q).PosDef ∧
    Floor (t+1) (realMat (next t E a).Q) ∧
    (∀ v, v ⬝ᵥ realMat (next t E a).Q *ᵥ v ≤ 8 * (v ⬝ᵥ realMat E.Q *ᵥ v)) ∧
    (next t E a).potential ≤ E.potential - decrease n ∧
    ∀ x ∈ E.carrier, FixedQuery.realVec a ⬝ᵥ x ≤ FixedQuery.realVec a ⬝ᵥ FixedQuery.realVec E.c →
      x ∈ (next t E a).carrier := by
  let A := FixedQuery.realVec a
  let Q := realMat E.Q
  let p := 1/(4*(precision n:ℝ))
  let F := baseForm Q A
  let S := shape (n:ℚ) (1/(precision n:ℚ)) E.Q a
  let R := realMat (rounded (mesh n t) S)
  let r := normalization (4 * precision n) (a ⬝ᵥ E.Q *ᵥ a)
  let c := center (n:ℚ) r E.c E.Q a
  have hd : (1:ℝ) < n := by exact_mod_cast hn
  have hprec : 0 < precision n := by unfold precision; positivity
  have hpp : 0 ≤ p := by unfold p; positivity
  have he : 1/(precision n:ℝ) = 4*p := by unfold p; ring
  have hA : A ≠ 0 := by
    intro h
    apply ha
    funext i
    simpa [A,FixedQuery.realVec] using congrFun h i
  have hpos := positive hp hA
  have hs : 0 < a ⬝ᵥ E.Q *ᵥ a := by
    change 0 < FixedQuery.realVec a ⬝ᵥ realMat E.Q *ᵥ FixedQuery.realVec a at hpos
    rw [← cast_quad] at hpos
    exact_mod_cast hpos
  have hS : realMat S = shape (n:ℝ) (1/(precision n:ℝ)) Q A := by
    simp only [S,cast_shape,Rat.cast_natCast,Rat.cast_div,Rat.cast_one]; rfl
  have hSp : (realMat S).PosDef := by rw [hS]; exact shape_posDef hd (by positivity) hp hA
  have hR : R.IsHermitian := sym_rounded hSp
  have hf (v : V n) : lower (t+1) * (v ⬝ᵥ v) ≤ F v := by
    apply le_trans _ (base_bounds hn hp hA v).1
    convert div_le_div_of_nonneg_right (hl v) (show (0:ℝ) ≤ 4 by norm_num) using 1
    unfold lower
    rw [pow_succ]; ring
  have hF (v : V n) : 0 ≤ F v :=
    (mul_nonneg (by unfold lower; positivity) (norm_nonneg v)).trans (hf v)
  have hb (v : V n) := rounded_bounds (mesh_pos hn t) S v
  have hsmall (v : V n) : (1+4*p)^2 * F v - 2*p*F v ≤ v ⬝ᵥ R *ᵥ v := by
    apply le_trans _ (hb v).1
    rw [hS,form_scale,he,mesh_eq hn]
    change _ ≤ (1+4*p)^2 * F v - _
    linarith only [mul_le_mul_of_nonneg_left (hf v) hpp]
  have hfloor : Floor (t+1) R := by
    intro v
    apply (hf v).trans
    linarith only [hsmall v,mul_nonneg hpp (hF v),mul_nonneg (sq_nonneg p) (hF v)]
  have hrp : R.PosDef := by
    apply PosDef.of_dotProduct_mulVec_pos hR
    intro v hv
    simp only [star_trivial]
    have hv0 := (base_bounds hn hp hA v).1
    change _ ≤ F v at hv0
    linarith only [hsmall v,hv0,positive hp hv,mul_nonneg hpp (hF v),
      mul_nonneg (sq_nonneg p) (hF v)]
  simp only [next,State.store_eq,State.potential,State.carrier]
  refine ⟨hrp,hfloor,?_,?_,?_⟩
  · intro v
    apply (hb v).2.trans
    rw [hS,form_scale]
    have h1 : 1/(precision n:ℝ) ≤ 1 := one_div_le_one_div_of_le
      (by norm_num : (0:ℝ) < 1) (by exact_mod_cast hprec) |>.trans (by norm_num)
    exact (mul_le_mul_of_nonneg_right (show (1+1/(precision n:ℝ))^2 ≤ 4 by
      nlinarith [show 0 ≤ 1/(precision n:ℝ) by positivity]) (hF v)).trans
        (by linarith only [(base_bounds hn hp hA v).2])
  · have hdiff : (realMat S - R).PosSemidef := by
      refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hSp.isHermitian.sub hR,fun v => ?_⟩
      simp only [star_trivial,sub_mulVec,dotProduct_sub]
      exact sub_nonneg.mpr (hb v).2
    apply le_trans (Real.log_le_log hrp.det_pos (det_mono hrp hdiff))
    rw [hS]
    exact shrink_log_det hn Q A hpos hp.det_pos
  · intro x hx cut v
    obtain ⟨hr,hr'⟩ := normalization_spec (p:=4*precision n) (by positivity) hs
    rw [cast_quad,Nat.cast_mul,Nat.cast_ofNat] at hr'
    have hh := retain hd (symmetry hp) hpos hr hr' hx cut v
    rw [form_scale,← show FixedQuery.realVec c =
        center (n:ℝ) (r:ℝ) (FixedQuery.realVec E.c) Q A by
          simp only [c,cast_center,Rat.cast_natCast]; rfl] at hh
    change (v ⬝ᵥ (x - FixedQuery.realVec (quant (mesh n t) ∘ c)))^2 ≤ v ⬝ᵥ R *ᵥ v
    rw [show x - FixedQuery.realVec (quant (mesh n t) ∘ c) = (x-FixedQuery.realVec c) -
        (FixedQuery.realVec (quant (mesh n t) ∘ c) - FixedQuery.realVec c) by abel,
      dotProduct_sub]
    exact absorb hpp (hF v) hh (center_err hn t c v (hf v)) (hsmall v)

end EllipsoidCut.Grid
