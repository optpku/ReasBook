/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26

/-! §7.5. A central cut in dimension at least two. The shape matrix
is represented by its quadratic support bounds. The direction used for the
center is normalized with an integer square root, with a compensating dilation.
This file concerns one step, not a bound on the size of iterated encodings. -/

namespace EllipsoidCut
open Matrix
open scoped Matrix
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n → ℝ
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def region (c : V n) (Q : M n) : Set (V n) :=
  {x | ∀ v : V n, (v ⬝ᵥ (x - c)) ^ 2 ≤ v ⬝ᵥ Q *ᵥ v}

private lemma bound_scalar {d z w t B : ℝ} (hd : 1 < d) (ht : t ≤ 0)
    (hz : z^2 ≤ B) (hr : (z - w*t)^2 ≤ B - w^2) :
    (z + w/(d+1))^2 ≤ d^2/(d^2-1) * (B - 2/(d+1)*w^2) := by
  have h1 : 0 < d - 1 := by linarith
  have h2 : 0 < d + 1 := by linarith
  have h3 : 0 < d^2 - 1 := by nlinarith
  have hw : w^2 ≤ B := by nlinarith [sq_nonneg (z - w*t)]
  suffices g : (d^2 - 1)*z^2 + 2*(d-1)*z*w + (2*d-1)*w^2 ≤ d^2*B by
    apply le_of_mul_le_mul_left _ h3
    rw [← sub_nonneg] at g ⊢
    convert g using 1
    field_simp
    ring
  by_cases h : 0 ≤ z*w
  · have hB : z^2 + w^2 ≤ B := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos h ht, sq_nonneg (w*t)]
    nlinarith only [mul_le_mul_of_nonneg_left hB (sq_nonneg d), sq_nonneg (z-(d-1)*w)]
  · have hneg : z*w < 0 := lt_of_not_ge h
    by_cases m : w^2 ≤ z^2
    · have hh : z*w ≤ -(w^2) := by
        nlinarith [mul_le_mul_of_nonneg_right m (sq_nonneg w)]
      nlinarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg d),
        mul_le_mul_of_nonneg_left hh h1.le, m]
    · have hh : z*w ≤ -(z^2) := by
        nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge m) (sq_nonneg z)]
      nlinarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg d),
        mul_le_mul_of_nonneg_left hh h1.le,
        mul_le_mul_of_nonneg_left (le_of_not_ge m) (sq_nonneg (d-1))]

private lemma round_shift {d z w B θ ε : ℝ} (hd : 1 < d)
    (hw : w^2 ≤ B) (hθ : |1-θ| ≤ ε)
    (he : (z + w/(d+1))^2 ≤ d^2/(d^2-1) * (B - 2/(d+1)*w^2)) :
    (z + θ*w/(d+1))^2 ≤ (1+ε)^2 * (d^2/(d^2-1) * (B - 2/(d+1)*w^2)) := by
  let R := d^2/(d^2-1) * (B - 2/(d+1)*w^2)
  have hR : 0 ≤ R := (sq_nonneg _).trans he
  have h1 : 0 < d^2 - 1 := by nlinarith
  have h2 : 0 < d+1 := by linarith
  have ha : (w/(d+1))^2 ≤ R := by
    calc
      _ ≤ d^2/(d^2-1)*(w^2 - 2/(d+1)*w^2) := by
        rw [show d^2/(d^2-1)*(w^2 - 2/(d+1)*w^2) = d^2 * (w/(d+1))^2 by
          field_simp; ring]
        exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
      _ ≤ R := mul_le_mul_of_nonneg_left (sub_le_sub hw le_rfl) (by positivity)
  have hb : |z + θ*w/(d+1)| ≤ (1+ε)*Real.sqrt R := by
    rw [show z + θ*w/(d+1) = (z+w/(d+1)) - (1-θ)*(w/(d+1)) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, add_mul, one_mul]
    exact add_le_add (Real.le_sqrt_of_sq_le (by rwa [sq_abs]))
      (mul_le_mul hθ (Real.le_sqrt_of_sq_le (by rwa [sq_abs])) (abs_nonneg _)
        ((abs_nonneg _).trans hθ))
  have hf := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hR] at hf
  exact hf

private lemma support_residual {Q : M n} (sym : Q.IsSymm)
    {c x : V n} (hx : x ∈ region c Q) (v u : V n) (hu : u ⬝ᵥ Q *ᵥ u = 1) :
    (v ⬝ᵥ (x-c) - (v ⬝ᵥ Q *ᵥ u) * (u ⬝ᵥ (x-c)))^2 ≤
      v ⬝ᵥ Q *ᵥ v - (v ⬝ᵥ Q *ᵥ u)^2 := by
  have hm : u ⬝ᵥ Q *ᵥ v = v ⬝ᵥ Q *ᵥ u := by
    rw [dotProduct_mulVec, ← mulVec_transpose, sym.eq, dotProduct_comm]
  have h := hx (v - (v ⬝ᵥ Q *ᵥ u) • u)
  simp only [sub_dotProduct, smul_dotProduct, mulVec_sub, mulVec_smul,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hu, hm] at h
  simp only [dotProduct_sub]
  convert h using 1 <;> ring

section Formula
variable {K : Type*} [Field K]
abbrev Mat (n : ℕ) (K : Type*) := Matrix (Fin n) (Fin n) K

def shape (d ε : K) (Q : Mat n K) (a : Fin n → K) : Mat n K :=
  let u := Q *ᵥ a
  let k := -(2 / (d+1)) / (a ⬝ᵥ u)
  ((1+ε)^2 * (d^2/(d^2-1))) • (Q + vecMulVec (k • u) u)

def center (d r : K) (c : Fin n → K) (Q : Mat n K) (a : Fin n → K) :=
  c - (1 / ((d+1)*r)) • (Q *ᵥ a)

lemma shape_form (d ε : K) (Q : Mat n K) (a v : Fin n → K) :
    v ⬝ᵥ (shape d ε Q a) *ᵥ v =
    (1+ε)^2 * (d^2/(d^2-1) * (v ⬝ᵥ Q *ᵥ v -
      2/(d+1)*((v ⬝ᵥ Q *ᵥ a)^2/(a ⬝ᵥ Q *ᵥ a)))) := by
  simp only [shape, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add,
    vecMulVec_mulVec, smul_eq_mul, op_smul_eq_mul, dotProduct_comm (Q *ᵥ a) v]
  ring

lemma shape_det (d ε : K) (Q : Mat n K) (a : Fin n → K)
    (ha : a ⬝ᵥ Q *ᵥ a ≠ 0) :
    (shape d ε Q a).det =
      ((1+ε)^2 * (d^2/(d^2-1)))^n * (Q.det * (1 - 2/(d+1))) := by
  let k := -(2 / (d+1)) / (a ⬝ᵥ Q *ᵥ a)
  have h : Q + vecMulVec (k • (Q *ᵥ a)) (Q *ᵥ a) =
      Q * (1 + replicateCol Unit (k • a) * replicateRow Unit (Q *ᵥ a)) := by
    have he : replicateCol Unit (k • a) * replicateRow Unit (Q *ᵥ a) =
        vecMulVec (k • a) (Q *ᵥ a) := by
      ext i j
      simp [Matrix.mul_apply, vecMulVec]
    rw [he, Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, mulVec_smul]
  simp only [shape, det_smul, Fintype.card_fin]
  rw [h, det_mul, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul,
    smul_eq_mul, dotProduct_comm (Q *ᵥ a) a]
  unfold k
  rw [div_mul_cancel₀ _ ha, ← sub_eq_add_neg]
end Formula

theorem retain {d ε r : ℝ} (hd : 1 < d) {c a : V n} {Q : M n}
    (sym : Q.IsSymm) (hs : 0 < a ⬝ᵥ Q *ᵥ a) (hr : 0 < r)
    (rounding : |1 - Real.sqrt (a ⬝ᵥ Q *ᵥ a) / r| ≤ ε)
    {x : V n} (hx : x ∈ region c Q) (cut : a ⬝ᵥ x ≤ a ⬝ᵥ c) :
    x ∈ region (center d r c Q a) (shape d ε Q a) := by
  let R := Real.sqrt (a ⬝ᵥ Q *ᵥ a)
  have hR : 0 < R := Real.sqrt_pos.mpr hs
  have hsq : R^2 = a ⬝ᵥ Q *ᵥ a := Real.sq_sqrt hs.le
  let u := R⁻¹ • a
  have hu : u ⬝ᵥ Q *ᵥ u = 1 := by
    simp only [u, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← hsq]
    field_simp
  have ht : u ⬝ᵥ (x-c) ≤ 0 := by
    rw [show u = R⁻¹ • a from rfl, smul_dotProduct, smul_eq_mul, dotProduct_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr cut)
  intro v
  have h := support_residual sym hx v u hu
  have hw : (v ⬝ᵥ Q *ᵥ u)^2 ≤ v ⬝ᵥ Q *ᵥ v :=
    sub_nonneg.mp ((sq_nonneg _).trans h)
  have h' := round_shift hd hw rounding (bound_scalar hd ht (hx v) h)
  have he : v ⬝ᵥ Q *ᵥ u = (v ⬝ᵥ Q *ᵥ a)/R := by
    simp only [u, mulVec_smul, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]
  rw [he,div_pow,hsq] at h'
  rw [shape_form]
  apply le_of_eq_of_le _ h'
  congr 1
  change _ = _ + R / r * _ / _
  rw [center, sub_sub_eq_add_sub, add_sub_right_comm, dotProduct_add, dotProduct_smul, smul_eq_mul]
  field_simp

/-- Dimension-dependent inflation. Its cost in log determinant is only
half the decrease guaranteed for the exact central cut. -/
def precision (n : ℕ) : ℕ := 4*n*(n+1)

private lemma ratio_log {d : ℝ} (hd : 1 < d) :
    d * Real.log ((1 + 1/(4*d*(d+1)))^2 * (d^2/(d^2-1))) +
      Real.log (1 - 2/(d+1)) ≤ -1/(2*(d+1)) := by
  have hd0 : 0 < d := by linarith
  have h2 : 0 < d^2-1 := by nlinarith
  have h3 : 0 < 1-2/(d+1) := sub_pos.mpr (by rw [div_lt_iff₀ (by positivity)]; linarith)
  let e := 1/(4*d*(d+1))
  let f := d^2/(d^2-1)
  have he : 0 < 1+e := by unfold e; positivity
  have hf : 0 < f := by unfold f; positivity
  have hh : f * (1-2/(d+1)) = (d/(d+1))^2 := by
    unfold f
    field_simp
    ring
  have hh' := congrArg Real.log hh
  rw [Real.log_mul hf.ne' h3.ne', Real.log_pow] at hh'
  change d*Real.log ((1+e)^2 * f) + _ ≤ _
  rw [Real.log_mul (by positivity) hf.ne',Real.log_pow]
  have hlog1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos he) hd0.le
  have hlog2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hf) (sub_nonneg.mpr hd.le)
  have hlog3 := Real.log_le_sub_one_of_pos (show 0 < d/(d+1) by positivity)
  have htotal : 2*(d*((1+e)-1)) + (d-1)*(f-1) + 2*(d/(d+1)-1) = -1/(2*(d+1)) := by
    unfold f e
    field_simp
    ring
  norm_num only [Nat.cast_ofNat] at hh' ⊢
  linarith only [hh', hlog1, hlog2, hlog3, htotal]

theorem shrink_log_det (hn : 1 < n) (Q : M n) (a : V n)
    (ha : 0 < a ⬝ᵥ Q *ᵥ a) (hp : 0 < Q.det) :
    Real.log (shape (n:ℝ) (1/(precision n:ℝ)) Q a).det ≤
      Real.log Q.det - 1/(2*((n:ℝ)+1)) := by
  have hd : (1:ℝ) < n := by exact_mod_cast hn
  have h2 : 0 < (n:ℝ)^2-1 := by nlinarith
  have h3 : 0 < 1-2/((n:ℝ)+1) := sub_pos.mpr (by rw [div_lt_iff₀ (by positivity)]; linarith)
  rw [shape_det _ _ _ _ ha.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_mul hp.ne' h3.ne']
  simp only [precision,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have h := ratio_log hd
  rw [neg_div] at h
  linarith only [h]

/-- An upper approximation to √s. No real arithmetic is used at runtime. -/
def rootUp (p : ℕ) (s : ℚ) : ℚ :=
  let m := s.num.natAbs * s.den * p^2
  ((m.sqrt + 1 : ℕ) : ℚ) / (s.den * (p:ℚ))

theorem rootUp_spec {p : ℕ} (hp : 0 < p) {s : ℚ} (hs : 0 < s) :
    0 < (rootUp p s : ℝ) ∧
      |1 - Real.sqrt (s:ℝ) / (rootUp p s : ℝ)| ≤ 1/(p:ℝ) := by
  let m := s.num.natAbs * s.den * p^2
  let D := (s.den:ℝ) * p
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hd : 0 < (s.den:ℝ) := by exact_mod_cast s.den_pos
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hD : 0 < D := mul_pos hd hp'
  have num : (s.num.natAbs:ℝ) = (s.num:ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr hs).le]
  have he : (Real.sqrt (s:ℝ)*D)^2 = (m:ℝ) := by
    rw [mul_pow, Real.sq_sqrt hs'.le]
    simp only [m,D,Nat.cast_mul,Nat.cast_pow,num,Rat.cast_def]
    field_simp
  have hp2 : p^2 ≤ m := le_mul_of_one_le_left (Nat.zero_le _) (Nat.mul_pos
    (Int.natAbs_pos.mpr (Rat.num_pos.mpr hs).ne') s.den_pos)
  have hpm : (p:ℝ) ≤ (m.sqrt:ℝ) := by
    exact_mod_cast Nat.le_sqrt.mpr (by simpa [pow_two] using hp2)
  have hlo : (m.sqrt:ℝ) ^ 2 ≤ (m:ℝ) := by exact_mod_cast Nat.sqrt_le' m
  have hhi : (m:ℝ) < ((m.sqrt:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' m
  have hl : (m.sqrt:ℝ) ≤ Real.sqrt (s:ℝ) * D := by
    nlinarith [show 0 ≤ Real.sqrt (s:ℝ) * D by positivity]
  have hu : Real.sqrt (s:ℝ) * D ≤ (m.sqrt:ℝ) + 1 := by nlinarith
  have hpz : 0 < (m.sqrt:ℝ) + 1 := by positivity
  rw [show (rootUp p s : ℝ) = ((m.sqrt:ℝ)+1)/D by
    unfold rootUp m D
    push_cast
    rfl]
  refine ⟨by positivity, ?_⟩
  rw [div_div_eq_mul_div, show 1 - Real.sqrt (s:ℝ)*D/((m.sqrt:ℝ)+1) =
      ((m.sqrt:ℝ)+1-Real.sqrt (s:ℝ)*D)/((m.sqrt:ℝ)+1) by rw [sub_div,div_self hpz.ne'],
    abs_of_nonneg
    (div_nonneg (sub_nonneg.mpr hu) hpz.le), div_le_div_iff₀ hpz hp']
  nlinarith [mul_le_mul_of_nonneg_right hl hp'.le]

/-- On rational squares use the exact root. This avoids injecting
unnecessary fresh denominators even on repeated coordinate cuts. -/
def normalization (p : ℕ) (s : ℚ) : ℚ :=
  let r := (s.num.natAbs.sqrt : ℚ) / s.den.sqrt
  if 0 < r ∧ r^2 = s then r else rootUp p s

lemma normalization_spec {p : ℕ} (hp : 0 < p) {s : ℚ} (hs : 0 < s) :
    0 < (normalization p s : ℝ) ∧
      |1 - Real.sqrt (s:ℝ) / (normalization p s : ℝ)| ≤ 1/(p:ℝ) := by
  unfold normalization
  dsimp only
  split
  · rename_i h
    let r := (s.num.natAbs.sqrt : ℚ) / s.den.sqrt
    have hr : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from h.1)
    have he : (r:ℝ)^2 = (s:ℝ) := by exact_mod_cast (show r^2 = s from h.2)
    refine ⟨hr, ?_⟩
    change |1 - Real.sqrt (s:ℝ) / (r:ℝ)| ≤ 1/(p:ℝ)
    rw [← he, Real.sqrt_sq hr.le, div_self hr.ne', sub_self, abs_zero]
    positivity
  · exact rootUp_spec hp hs

lemma symmetry {Q : M n} (h : Q.PosDef) : Q.IsSymm := by
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian

lemma positive {Q : M n} (h : Q.PosDef) {a : V n} (ha : a ≠ 0) :
    0 < a ⬝ᵥ Q *ᵥ a := by
  simpa using h.dotProduct_mulVec_pos ha

lemma shape_posDef {d ε : ℝ} (hd : 1 < d) (he : 0 ≤ ε)
    {Q : M n} (hp : Q.PosDef) {a : V n} (ha : a ≠ 0) :
    (shape d ε Q a).PosDef := by
  have hs := positive hp ha
  have sym := symmetry hp
  have h2 : 0 < d^2 - 1 := by nlinarith
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    have h : Q j i = Q i j := congrFun (congrFun sym.eq i) j
    simp only [shape, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
      vecMulVec_apply,Pi.smul_apply, smul_eq_mul, h]
    ring
  · intro v hv
    simp only [star_trivial, shape_form]
    have hvp := positive hp hv
    let R := Real.sqrt (a ⬝ᵥ Q *ᵥ a)
    have hr : 0 < R := Real.sqrt_pos.mpr hs
    have hsq : R^2 = a ⬝ᵥ Q *ᵥ a := Real.sq_sqrt hs.le
    have hc : (0:V n) ∈ region 0 Q := by
      intro w
      simpa using hp.posSemidef.dotProduct_mulVec_nonneg w
    have hu : (R⁻¹ • a) ⬝ᵥ Q *ᵥ (R⁻¹ • a) = 1 := by
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← hsq]
      field_simp
    have h := support_residual sym hc v _ hu
    have hq := sub_nonneg.mp ((sq_nonneg _).trans h)
    rw [mulVec_smul,dotProduct_smul,smul_eq_mul,← div_eq_inv_mul,div_pow,hsq] at hq
    have hcoef : 2/(d+1) < 1 := by rw [div_lt_iff₀ (by linarith)]; linarith
    have ht := (mul_le_mul_of_nonneg_left hq (show 0 ≤ 2/(d+1) by positivity)).trans_lt
      (mul_lt_of_lt_one_left hvp hcoef)
    exact mul_pos (by positivity) (mul_pos (by positivity) (sub_pos.mpr ht))

abbrev Vec (n : ℕ) := Fin n → ℚ

noncomputable def realMat (Q : Mat n ℚ) : M n := Q.map (Rat.castHom ℝ)
open FixedQuery

lemma cast_quad (Q : Mat n ℚ) (a : Vec n) :
    ((a ⬝ᵥ Q *ᵥ a : ℚ) : ℝ) = realVec a ⬝ᵥ realMat Q *ᵥ realVec a := by
  simp [realVec, realMat, Matrix.mulVec, dotProduct]

lemma cast_shape (d ε : ℚ) (Q : Mat n ℚ) (a : Vec n) :
    realMat (shape d ε Q a) = shape (d:ℝ) (ε:ℝ) (realMat Q) (realVec a) := by
  ext i j
  simp only [shape,realMat,Matrix.map_apply,Matrix.smul_apply,Matrix.add_apply,vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
  simp [realVec, Matrix.mulVec,dotProduct]

lemma cast_center (d r : ℚ) (c : Vec n) (Q : Mat n ℚ) (a : Vec n) :
    realVec (center d r c Q a) = center (d:ℝ) (r:ℝ) (realVec c) (realMat Q) (realVec a) := by
  funext i
  simp [center,realMat,realVec, Matrix.mulVec, dotProduct]

structure State (n : ℕ) where
  c : Vec n
  Q : Mat n ℚ

def State.carrier (E : State n) := region (realVec E.c) (realMat E.Q)
noncomputable def State.potential (E : State n) := Real.log (realMat E.Q).det

/-- Store all entries before the next cut so that reading a coordinate
does not recursively recompute previous matrix products. -/
def State.store (E : State n) : State n :=
  let c := Vector.ofFn E.c
  let Q := Vector.ofFn (fun i => Vector.ofFn (E.Q i))
  ⟨fun i => c.get i, Matrix.of fun i j => (Q.get i).get j⟩

lemma State.store_eq (E : State n) : E.store = E := by
  cases E
  simp [State.store, Matrix.of]
  rfl

/-- The exact rational code for the update, with a rounded square root. -/
def State.update (E : State n) (a : Vec n) : State n :=
  let r := normalization (precision n) (a ⬝ᵥ E.Q *ᵥ a)
  State.store ⟨center n r E.c E.Q a, shape n (1/(precision n:ℚ)) E.Q a⟩

noncomputable def decrease (n : ℕ) : ℝ := 1/(2*((n:ℝ)+1))

theorem update_spec (hn : 1 < n) (E : State n) (hp : (realMat E.Q).PosDef)
    {a : Vec n} (ha : a ≠ 0) :
    (realMat (E.update a).Q).PosDef ∧
    (E.update a).potential ≤ E.potential - decrease n ∧
    ∀ x ∈ E.carrier, realVec a ⬝ᵥ x ≤ realVec a ⬝ᵥ realVec E.c →
      x ∈ (E.update a).carrier := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp' : 0 < precision n := by unfold precision; positivity
  have ha' : realVec a ≠ 0 := by
    intro h
    apply ha
    funext i
    simpa [realVec] using congrFun h i
  have hpos := positive hp ha'
  have hs : 0 < a ⬝ᵥ E.Q *ᵥ a := by
    rw [← cast_quad] at hpos
    exact_mod_cast hpos
  obtain ⟨hr,hr'⟩ := normalization_spec hp' hs
  rw [cast_quad] at hr'
  simp only [State.carrier,State.potential,State.update,State.store_eq,cast_shape,cast_center,
    Rat.cast_natCast,Rat.cast_div,Rat.cast_one]
  exact ⟨shape_posDef hn' (by positivity) hp ha',
    shrink_log_det hn _ _ hpos hp.det_pos,
    fun _ hx cut => retain hn' (symmetry hp) hpos hr hr' hx cut⟩

inductive Result (n : ℕ)
  | found (x : Vec n)
  | empty
  | remaining (E : State n)
  | invalid

/-- A run spends one oracle call per iteration. Exhaustion reports the
residual ellipsoid, never an unjustified assertion of infeasibility. -/
def run (oracle : Vec n → Action n) : ℕ → State n → Result n
  | 0, E => .remaining E
  | k+1, E =>
    match oracle E.c with
    | .inside => .found E.c
    | .cut a _ => if a = 0 then .empty else run oracle k (E.update a)
    | _ => .invalid

def Correct (P : Set (V n)) (initial : State n) (k : ℕ) : Result n → Prop
  | .found x => realVec x ∈ P
  | .empty => P = ∅
  | .remaining E => (realMat E.Q).PosDef ∧ P ⊆ E.carrier ∧
      E.potential ≤ initial.potential - k * decrease n
  | .invalid => False

theorem run_correct {P : Set (V n)} (hn : 1 < n)
    {oracle : Vec n → Action n} (sep : ∀ q, Separates P q (oracle q))
    (k : ℕ) (E : State n) (hp : (realMat E.Q).PosDef) (hP : P ⊆ E.carrier) :
    Correct P E k (run oracle k E) := by
  induction k generalizing E with
  | zero => exact ⟨hp,hP,by simp⟩
  | succ k ih =>
    have h := sep E.c
    rw [run]
    cases e : oracle E.c <;> rw [e] at h
    case inside => exact h
    case cut a b =>
      simp only [Separates] at h
      dsimp only
      split
      · rename_i ha
        apply Set.eq_empty_of_forall_notMem
        intro z hz
        have hh := (h.1 z hz).trans_lt h.2
        simp [ha,realVec,dotProduct] at hh
      · rename_i ha
        obtain ⟨hq,hd,keep⟩ := update_spec hn E hp ha
        have hP' : P ⊆ (E.update a).carrier :=
          fun x hx => keep x (hP hx) ((h.1 x hx).trans h.2.le)
        have recOk := ih (E.update a) hq hP'
        cases er : run oracle k (E.update a) <;> rw [er] at recOk
        case remaining G =>
          refine ⟨recOk.1,recOk.2.1,?_⟩
          rw [Nat.cast_succ]
          linarith only [hd, recOk.2.2]
        all_goals exact recOk
    all_goals contradiction

/-- Use the actual executable query code, with its answer checked by the
previous file's semantics proof. -/
theorem run_plan_correct {P : Set (V n)} (hn : 1 < n) (s : LinearSeparationSolver P)
    (k : ℕ) (E : State n) (hp : (realMat E.Q).PosDef) (hP : P ⊆ E.carrier) :
    Correct P E k (run (fun q => (s.program.run q).1.1) k E) :=
  run_correct hn (fun q => (s.execution q).1) k E hp hP

end EllipsoidCut
