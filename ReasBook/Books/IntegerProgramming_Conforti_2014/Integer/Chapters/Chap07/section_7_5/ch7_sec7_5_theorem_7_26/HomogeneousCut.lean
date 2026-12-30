/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.HomogeneousCost

/-! Scale any valid inequality into the normalized polar, then
read back a strict separator from a positive violation. -/
namespace EllipsoidCut.Grid.Homogeneous
open EncodingSize FixedQuery
open scoped Matrix
variable {n m : ℕ}

lemma normalized {P : Set (V n)} {a : V n} {b : ℝ} (h : ∀ x ∈ P, a ⬝ᵥ x ≤ b)
    {q : Vec n} (hq : b < a ⬝ᵥ realVec q) :
    ∃ u ∈ polar P, 1 < realVec (lift q) ⬝ᵥ u := by
  let w := 1+|b|+‖a‖
  have hw : 0 < w := by unfold w; positivity
  let r := w⁻¹
  have hr : 0 < r := inv_pos.mpr hw
  have sm (x : ℝ) (hx : |x| ≤ w) : |r*x| ≤ 1 := by
    rw [abs_mul,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hx hr.le).trans_eq (inv_mul_cancel₀ hw.ne')
  let u : V (n+1) := Fin.cons (1-r*b) (r • a)
  have h0 : u 0 = 1-r*b := by simp [u]
  have he : rest u = r • a := by ext; simp [u,rest]
  refine ⟨u,⟨?_,fun x hx => ?_⟩,?_⟩
  · intro j
    cases j using Fin.cases with
    | zero =>
      rw [h0]
      have hb := abs_le.mp (sm b (by unfold w; linarith [_root_.norm_nonneg a]))
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    | succ j =>
      have ha : |a j| ≤ w := by
        rw [← Real.norm_eq_abs]
        apply (norm_le_pi_norm a j).trans
        unfold w
        linarith [abs_nonneg b]
      simpa [u] using (sm _ ha).trans (by norm_num : (1:ℝ) ≤ 2)
  · rw [h0,he,smul_dotProduct,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (h x hx) hr.le]
  · rw [pair,h0,he,smul_dotProduct,smul_eq_mul]
    linarith only [mul_lt_mul_of_pos_left hq hr]

def rhs (u : Vec (n+1)) := (Cell.read 1).sub (Cell.read (u 0))

def extract (u : Vec (n+1)) (v : ℚ) : Action n × ℕ :=
  let t := QueryBits.lt 1 v
  if t.1 then (.cut (tail u) (rhs u).val,t.2+2+rationalVector (tail u)+put (rhs u))
  else (.inside,t.2+2)

lemma extract_ok {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {P : Set (V n)} (e : P = rational_matrix_polyhedron A b)
    {u : Vec (n+1)} {q : Vec n} (ho : Optimizes (polar P) (lift q) (.vertex u)) :
    Separates P q (extract u (lift q ⬝ᵥ u)).1 := by
  simp only [extract,QueryBits.lt_iff]
  split
  · rename_i ht
    have h : 1 < realVec (lift q) ⬝ᵥ realVec u := by rw [← cast_dot]; exact_mod_cast ht
    rw [pair] at h
    simp only [Separates,rhs,Cell.sub_val,Cell.read,Rat.cast_sub,Rat.cast_one]
    refine ⟨fun z hz => ?_,?_⟩
    · rw [le_sub_iff_add_le']
      exact ho.1.2 z hz
    · rw [sub_lt_iff_lt_add']
      exact h
  · rename_i ht
    have h : realVec (lift q) ⬝ᵥ realVec u ≤ 1 := by
      rw [← cast_dot]
      exact_mod_cast le_of_not_gt ht
    change realVec q ∈ P
    rw [e,mem_rational_matrix_polyhedron]
    intro j
    change realVec (A j) ⬝ᵥ realVec q ≤ (b j:ℝ)
    by_contra! hn
    obtain ⟨z,hz,he⟩ := normalized (P:=P) (fun y hy => by
      rw [e] at hy; exact (mem_rational_matrix_polyhedron _ _ _).mp hy j) hn
    exact he.not_ge ((ho.2 z hz).trans h)

def extractCost (U : ℕ) :=
  let w := 4*(rational 1+U+2)+15
  QueryBits.bound (rational 1+U)+2+U+(Cell.cap w+w)

lemma extract_le {u : Vec (n+1)} {v : ℚ} {U : ℕ}
    (hu : rationalVector u+rational v ≤ U) : (extract u v).2 ≤ extractCost U := by
  have h : rationalVector u ≤ U := by omega
  have hv : rational v ≤ U := by omega
  have ht := (QueryBits.lt_cost_le 1 v).trans
    (QueryBits.bound_mono (Nat.add_le_add_left hv _))
  have hb := Frame.put_le ((Cell.read_safe (x:=1) le_rfl).sub
    (Cell.read_safe ((coord_bits u 0).trans h)))
  simp only [extract,extractCost]
  split
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right ht _) ((tail_bits u).trans h)) hb
  · dsimp only; omega

def separate (t : Parameters) (L : ℕ) (p : Plan n) (q : Vec n) : Action n × ℕ :=
  let z := Callback.convertPlan t (L+1) (code p) (lift q)
  let w := L+2+rationalVector (lift q)+z.2
  match z.1 with
  | none => (.inside,w+1)
  | some (u,v) =>
    let b := extract u v
    (b.1,w+b.2)

end EllipsoidCut.Grid.Homogeneous
