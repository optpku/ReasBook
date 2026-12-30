/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PlaneStep

/-! Strict separation via a section of the homogeneous support set.
At a point q outside P the violation may be scaled to at least one.
There is no bound or uniqueness requirement on oracle maximizers. -/
namespace EllipsoidCut.Grid.DualLevel
open EncodingSize FixedQuery Homogeneous Eliminate
open scoped Matrix
variable {n m : ℕ}

def level (q : Vec n) : Chart n := ⟨0,lift q,2⟩

def normals (P : Set (V n)) (q : Vec n) := reduced (level q) (Replay.support P)

lemma level_eq (q : Vec n) (a : V n) :
    rest (embed (level q) a) = a ∧
    embed (level q) a 0 = 2-a ⬝ᵥ realVec q := by
  have h : drop (0 : Fin (n+1)) (lift q) = q := by
    ext i; simp [drop,lift]
  constructor
  · ext i; simp [rest,embed,level]
  · simp only [level,embed,Fin.insertNth_apply_same,h]
    rw [dotProduct_comm]; simp [lift]

lemma mem {P : Set (V n)} {q : Vec n} {a : V n} :
    a ∈ normals P q ↔ ∀ x ∈ P, a ⬝ᵥ x + 1 ≤ a ⬝ᵥ realVec q := by
  change (∀ x ∈ P, embed (level q) a 0 + rest (embed (level q) a) ⬝ᵥ x ≤ 1) ↔ _
  rw [(level_eq q a).1,(level_eq q a).2]
  exact forall_congr' fun x => forall_congr' fun _ => by constructor <;> intro <;> linarith

def spanBits (n L Q : ℕ) := L+gapBits n L Q

lemma gap {a : Vec n} {b : ℚ} {L : ℕ} (ha : ∀ j, rational (a j) ≤ L)
    (hb : rational b ≤ L) (q : Vec n) (hv : (b:ℝ) < realVec a ⬝ᵥ realVec q) :
    ((2:ℝ)^gapBits n L (rationalVector q))⁻¹ ≤ realVec a ⬝ᵥ realVec q-b := by
  have h := slack (a:=-a) (b:=-b) (L:=L) (H:=rationalVector q)
    (fun j => by rw [Pi.neg_apply,Cell.neg_size]; exact ha j)
    (by rw [Cell.neg_size]; exact hb) le_rfl
  have hn : realVec (-a) = -realVec a := by ext; simp [realVec]
  rw [hn,neg_dotProduct,Rat.cast_neg] at h
  linarith only [h (neg_lt_neg hv)]

inductive Side
  | zero | plus | minus
  deriving DecidableEq, Repr

def mark (D : ℕ) : Side → ℚ
  | .zero => 0
  | .plus => 2^D
  | .minus => -(2^D)

def pin (n D : ℕ) (s : Side) : Chart n := ⟨0,Reduce.axis 0,mark D s⟩

def slice (P : Set (V (n+1))) (q : Vec (n+1)) (D : ℕ) (s : Side) :=
  reduced (pin n D s) (normals P q)

lemma place {P : Set (V (n+1))} {q : Vec (n+1)} {D : ℕ} {s : Side}
    {a : V (n+1)} (ha : a ∈ normals P q) (h0 : a 0 = (mark D s:ℝ)) :
    (slice P q D s).Nonempty := by
  let h := pin n D s
  have hv : h.Valid {a} := by
    refine ⟨by simp [h,pin,Reduce.axis],fun x hx => ?_⟩
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact (Reduce.axis_dot 0 a).trans h0
  refine ⟨drop h.i a,?_⟩
  change embed h (drop h.i a) ∈ normals P q
  rwa [cover hv (Set.mem_singleton _)]

lemma scale (G L : ℕ) (x : ℝ) (hx : |x| ≤ (2:ℝ)^L) :
    ∃ r : ℝ, (2:ℝ)^G ≤ r ∧ ∃ s : Side, r*x = (mark (L+G) s : ℝ) := by
  by_cases h : x = 0
  · exact ⟨_,le_rfl,.zero,by simp [h,mark]⟩
  have hp := abs_pos.mpr h
  refine ⟨2^(L+G)/|x|,(le_div_iff₀ hp).mpr ?_,?_⟩
  · rw [pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  · rcases lt_or_gt_of_ne h with hn|hn
    · refine ⟨.minus,?_⟩
      rw [abs_of_neg hn,div_neg,neg_mul,div_mul_cancel₀ _ h]
      simp [mark]
    · refine ⟨.plus,?_⟩
      rw [abs_of_pos hn,div_mul_cancel₀ _ h]
      simp [mark]

end EllipsoidCut.Grid.DualLevel
