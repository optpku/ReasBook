/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.OpaqueCone

/-! At zero height query a finite point on the proposed ray. A positive
row slope is bounded away from zero by its rational encoding. No row is
read by the probe. -/
namespace EllipsoidCut.Grid.Opaque
open EncodingSize FixedQuery Homogeneous Truncate
open scoped Matrix
variable {n m : ℕ}

def digits (n L X Q : ℕ) := 2*(n*L+L+X+Q)+3
def power (n L X Q : ℕ) := digits n L X Q+digits n L X Q+2

lemma slope_test {u v b : ℚ} {D : ℕ} (hu : rational u ≤ D) (hv : rational v ≤ D)
    (hb : rational b ≤ D) (he : (u:ℝ)+(2:ℝ)^(D+D+2)*v ≤ b) : (v:ℝ) ≤ 0 := by
  by_contra! hp
  have hg := positive_gap hv (by exact_mod_cast hp)
  have h : 4*(2:ℝ)^D ≤ (2:ℝ)^(D+D+2)*v := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (2:ℝ)^(D+D+2)))
    rw [pow_add,pow_add]
    field_simp
    norm_num
  linarith only [he,h,(abs_le.mp (abs_le_pow hu)).1,(abs_le.mp (abs_le_pow hb)).2,
    show 0 < (2:ℝ)^D by positivity]

lemma large_step {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {L Q : ℕ}
    (ha : ∀ i j, rational (A i j) ≤ L) (hb : ∀ i, rational (b i) ≤ L)
    {x d : Vec n} (hx : realVec x ∈ rational_matrix_polyhedron A b)
    (hd : rationalVector d ≤ Q)
    (hp : realVec x+(2:ℝ)^power n L (rationalVector x) Q • realVec d ∈
      rational_matrix_polyhedron A b) :
    realVec d ∈ directions (rational_matrix_polyhedron A b) := by
  rw [directions_eq ⟨_,hx⟩]
  apply (mem_rational_matrix_polyhedron _ _ _).mpr
  intro i
  let D := digits n L (rationalVector x) Q
  have hA := vec_le (ha i)
  have hu : rational (A i ⬝ᵥ x) ≤ D := (dot_bits _ _).trans (by unfold D digits; omega)
  have hv : rational (A i ⬝ᵥ d) ≤ D := (dot_bits _ _).trans (by unfold D digits; omega)
  have hw : rational (b i) ≤ D := (hb i).trans (by unfold D digits; omega)
  have hi := (mem_rational_matrix_polyhedron _ _ _).mp hp i
  change realVec (A i) ⬝ᵥ (_ + _ • _) ≤ (b i:ℝ) at hi
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,← cast_dot,← cast_dot] at hi
  change realVec (A i) ⬝ᵥ realVec d ≤ ((0:ℚ):ℝ)
  rw [Rat.cast_zero,← cast_dot]
  exact slope_test hu hv hw hi

def probeCell (L : ℕ) (x : Vec n) (u : Vec (n+1)) (i : Fin n) :=
  let r := Cell.read (u i.succ)
  if u 0 = 0 then
    let E := power n L (rationalVector x) (rationalVector u)
    (Cell.read (x i)).add ((Cell.natural (2^E)).mul r)
  else r.div (Cell.read (u 0))

def probe (L : ℕ) (x : Vec n) (u : Vec (n+1)) :=
  let v := Vector.ofFn (probeCell L x u)
  (fun i => (v.get i).val, ∑ i, put (v.get i))

lemma zero_probe (L : ℕ) (x : Vec n) {u : Vec (n+1)} (h : u 0 = 0) :
    realVec (probe L x u).1 =
      realVec x+(2:ℝ)^power n L (rationalVector x) (rationalVector u) • rest (realVec u) := by
  ext i
  simp [realVec,probe,probeCell,rest,h,Cell.read,Cell.natural]

lemma pos_probe (L : ℕ) (x : Vec n) {u : Vec (n+1)} (h : 0 < realVec u 0) :
    realVec (probe L x u).1 = (realVec u 0)⁻¹ • rest (realVec u) := by
  have he : u 0 ≠ 0 := by exact_mod_cast (show (u 0:ℝ) ≠ 0 from h.ne')
  ext i
  simp [realVec,probe,probeCell,rest,he,Cell.read,div_eq_mul_inv,mul_comm]

lemma inside {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {L : ℕ}
    (ha : ∀ i j, rational (A i j) ≤ L) (hb : ∀ i, rational (b i) ≤ L)
    {x : Vec n} (hx : realVec x ∈ rational_matrix_polyhedron A b)
    {u : Vec (n+1)} (hu : 0 ≤ realVec u 0)
    (hp : realVec (probe L x u).1 ∈ rational_matrix_polyhedron A b) :
    realVec u ∈ perspective (rational_matrix_polyhedron A b) := by
  refine ⟨hu,fun he => ?_,fun ht => ?_⟩
  · have hz : u 0 = 0 := by exact_mod_cast (show (u 0:ℝ) = 0 from he)
    rw [zero_probe _ _ hz] at hp
    exact large_step ha hb hx (tail_bits u) hp
  · rwa [← pos_probe L x ht]

def normal (a : Vec n) (b : ℚ) : Vec (n+1) := Fin.cons (-b) a

lemma pairing (a : Vec n) (b : ℚ) (y : V (n+1)) :
    realVec (normal a b) ⬝ᵥ y = realVec a ⬝ᵥ rest y-y 0*b := by
  simp [realVec,normal,dotProduct,rest,Fin.sum_univ_succ]
  ring

lemma valid {P : Set (V n)} {x : Vec n} (hx : realVec x ∈ P)
    {a : Vec n} {b : ℚ} (h : ∀ z ∈ P, realVec a ⬝ᵥ z ≤ (b:ℝ)) :
    ∀ y ∈ perspective P, realVec (normal a b) ⬝ᵥ y ≤ ((0:ℚ):ℝ) := by
  intro y hy
  rw [pairing,Rat.cast_zero,sub_nonpos]
  rcases hy.1.eq_or_lt with he|hp
  · rw [← he,zero_mul]
    apply Slack.slope (u:=realVec a ⬝ᵥ realVec x) (w:=(b:ℝ))
    intro t ht
    simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul] using
      h _ (hy.2.1 he.symm _ hx t ht)
  · have hh := h _ (hy.2.2 hp)
    rwa [dotProduct_smul,smul_eq_mul,inv_mul_le_iff₀ hp] at hh

lemma violated {x a : Vec n} {b : ℚ} {L : ℕ} {u : Vec (n+1)}
    (hu : 0 ≤ realVec u 0) (hx : realVec a ⬝ᵥ realVec x ≤ (b:ℝ))
    (h : (b:ℝ) < realVec a ⬝ᵥ realVec (probe L x u).1) :
    ((0:ℚ):ℝ) < realVec (normal a b) ⬝ᵥ realVec u := by
  rw [pairing,Rat.cast_zero,sub_pos]
  rcases hu.eq_or_lt with he|hp
  · have hz : u 0 = 0 := by exact_mod_cast (show (u 0:ℝ) = 0 from he.symm)
    rw [zero_probe _ _ hz,dotProduct_add,dotProduct_smul,smul_eq_mul] at h
    rw [← he,zero_mul]
    exact pos_of_mul_pos_right (by linarith only [hx,h] :
      0 < (2:ℝ)^power n L (rationalVector x) (rationalVector u) *
        (realVec a ⬝ᵥ rest (realVec u))) (by positivity)
  · rw [pos_probe _ _ hp,dotProduct_smul,smul_eq_mul,lt_inv_mul_iff₀ hp] at h
    exact h

end EllipsoidCut.Grid.Opaque
