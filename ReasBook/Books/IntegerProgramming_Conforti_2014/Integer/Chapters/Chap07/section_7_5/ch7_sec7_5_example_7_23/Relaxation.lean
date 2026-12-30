/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.Uniform
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.SlackCost

/-! Phase I for Example 7.23. Keep every capacity nonnegative and relax
only the degree and cut rows by 3t. The slack and capacities stay in [0,1].
This leaves the separation subproblem an ordinary weighted minimum cut. -/
namespace Subtour723.PhaseI
open FixedQuery EncodingSize EllipsoidCut.Grid Homogeneous
open scoped Matrix
variable {n m : ℕ}

def lower (a : Mask m) : Row (m+1) := (Fin.cons (-3) (-coeff a), -2)
def upper (a : Mask m) : Row (m+1) := (Fin.cons (-3) (coeff a), 2)
def localRows (E : Edges n m) : List (Row (m+1)) :=
  (List.finRange (m+1)).map nonnegRow ++
  (List.finRange (m+1)).map upperRow ++
  (List.finRange n).map (fun v => lower (inc E v)) ++
  (List.finRange n).map (fun v => upper (inc E v))

def body (E : Edges n m) : Set (Fin (m+1) → ℝ) :=
  {z | (∀ r ∈ localRows E, Holds r z) ∧
    ∀ c, Proper (List.finRange n) c → Holds (lower (cut E c)) z}

lemma lower_dot (a : Mask m) (z : Fin (m+1) → ℝ) :
    realVec (lower a).1 ⬝ᵥ z = -3*z 0 - total a (rest z) := by
  have h : realVec (-coeff a) = -realVec (coeff a) := by ext; simp [realVec]
  rw [show realVec (lower a).1 ⬝ᵥ z = -3*z 0 + realVec (-coeff a) ⬝ᵥ rest z by
    simp [lower,realVec,dotProduct,Fin.sum_univ_succ,rest],h,neg_dotProduct,sub_eq_add_neg]
  rfl

lemma upper_dot (a : Mask m) (z : Fin (m+1) → ℝ) :
    realVec (upper a).1 ⬝ᵥ z = -3*z 0 + total a (rest z) := by
  simp [upper,realVec,dotProduct,Fin.sum_univ_succ,rest,total]

lemma lower_iff (a : Mask m) (z : Fin (m+1) → ℝ) :
    Holds (lower a) z ↔ 2 ≤ total a (rest z) + 3*z 0 := by
  rw [Holds,lower_dot]
  change _ ≤ ((-2:ℚ) : ℝ) ↔ _
  norm_num

lemma upper_iff (a : Mask m) (z : Fin (m+1) → ℝ) :
    Holds (upper a) z ↔ total a (rest z) ≤ 2 + 3*z 0 := by
  rw [Holds,upper_dot]
  change _ ≤ ((2:ℚ) : ℝ) ↔ _
  norm_num
  constructor <;> intro <;> linarith

lemma local_iff (E : Edges n m) (z : Fin (m+1) → ℝ) :
    (∀ r ∈ localRows E, Holds r z) ↔
    (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
    (∀ v, 2 ≤ total (inc E v) (rest z) + 3*z 0) ∧
    (∀ v, total (inc E v) (rest z) ≤ 2 + 3*z 0) := by
  simp only [localRows,List.forall_mem_append,List.forall_mem_map,List.mem_finRange,
    forall_const,holds_nonneg,holds_upper,lower_iff,upper_iff]
  exact ⟨fun h => ⟨fun i => ⟨h.1.1.1 i,h.1.1.2 i⟩,h.1.2,h.2⟩,
    fun h => ⟨⟨⟨fun i => (h.1 i).1,fun i => (h.1 i).2⟩,h.2.1⟩,h.2.2⟩⟩

lemma zero_face (E : Edges n m) (z : Fin (m+1) → ℝ) (hz : z 0 = 0) :
    z ∈ body E ↔ rest z ∈ poly E := by
  simp only [body,Set.mem_setOf_eq,local_iff,lower_iff,hz,mul_zero,add_zero,poly]
  constructor
  · rintro ⟨⟨ha,hb,hc⟩,hd⟩
    exact ⟨fun i => ha i.succ,fun v => le_antisymm (hc v) (hb v),hd⟩
  · rintro ⟨ha,hb,hc⟩
    refine ⟨⟨?_,fun v => (hb v).ge,fun v => (hb v).le⟩,hc⟩
    rw [Fin.forall_fin_succ,hz]
    exact ⟨⟨le_rfl,zero_le_one⟩,ha⟩

lemma zero_mem (E : Edges n m) (x : Fin m → ℝ) :
    (Fin.cons 0 x : Fin (m+1) → ℝ) ∈ body E ↔ x ∈ poly E := by
  rw [zero_face _ _ (by simp),show rest (Fin.cons 0 x : Fin (m+1) → ℝ) = x by ext; simp [rest]]

lemma bounded (E : Edges n m) : Bornology.IsBounded (body E) := by
  apply (isCompact_Icc (a:= (0 : Fin (m+1) → ℝ)) (b:=fun _ => (1:ℝ))).isBounded.subset
  intro z hz
  have h := ((local_iff E z).mp hz.1).1
  exact ⟨fun i => (h i).1,fun i => (h i).2⟩

def short (r : Row m) := (∀ j, rational (r.1 j) ≤ 4) ∧ rational r.2 ≤ 4

lemma short_small {r : Row m} (h : short r) : Small r := by
  refine ⟨?_,h.2⟩
  unfold rationalVector
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h.1 j)).trans (by simp)

lemma plus_short (a : Mask m) (j : Fin m) : rational (coeff a j) ≤ 4 := by
  unfold coeff
  split <;> decide
lemma minus_short (a : Mask m) (j : Fin m) : rational ((-coeff a) j) ≤ 4 := by
  rw [Pi.neg_apply]
  unfold coeff
  split <;> decide

lemma lower_short (a : Mask m) : short (lower a) := by
  refine ⟨?_,by change rational (-2) ≤ 4; decide⟩
  simp only [lower,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  exact ⟨by decide,minus_short _⟩

lemma upper_short (a : Mask m) : short (upper a) := by
  refine ⟨?_,by change rational 2 ≤ 4; decide⟩
  simp only [upper,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  exact ⟨by decide,plus_short _⟩

lemma local_short (E : Edges n m) : ∀ r ∈ localRows E, short r := by
  simp only [localRows,List.forall_mem_append,List.forall_mem_map]
  exact ⟨⟨⟨fun i _ => ⟨minus_short _,by change rational 0 ≤ 4; decide⟩,
    fun i _ => ⟨plus_short _,by change rational 1 ≤ 4; decide⟩⟩,
    fun _ _ => lower_short _⟩,fun _ _ => upper_short _⟩

end Subtour723.PhaseI
