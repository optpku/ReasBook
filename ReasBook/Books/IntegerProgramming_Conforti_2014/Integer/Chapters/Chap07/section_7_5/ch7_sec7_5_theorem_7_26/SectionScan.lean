/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ScanGuard

/-! Run the nonemptiness test on a bounded polytope which always contains
the zero vector, even for inconsistent row systems. -/
namespace EllipsoidCut.Grid.Guard
open EncodingSize FixedQuery Homogeneous Truncate
open scoped Matrix
variable {n m : ℕ}

def liftRows : Plan n → Plan (n+1) × ℕ
  | .emit _ => (.emit .inside,2)
  | .test a b _ p =>
    let z := liftRows p
    (addRow (Fin.cons (-b) a) 0 z.1,z.2+3*(rationalVector a+rational b+6))

def sectionPlan (p : Plan n) := clip 0 (addRow (Slack.low n) 0 (liftRows p).1)

lemma section_eq (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    sectionPlan (table A b) = clip 0 (table (homogenize A b) 0) := by
  have aux (l : List (Fin m)) :
      (liftRows (rows A b l)).1 = rows (homogenize A b) 0 (l.map Fin.succ) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have h : homogenize A b i.succ = Fin.cons (-b i) (A i) := by funext; simp [homogenize]
      simp [rows,liftRows,ih,addRow,h]
  have hl : homogenize A b 0 = Slack.low n := by funext; simp [homogenize]
  simp only [sectionPlan,table,aux,List.finRange_succ (n:=m),rows,hl,Pi.zero_apply,addRow]

lemma lift_le {U : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (hm : m ≤ U) (ha : ∀ i j, rational (A i j) ≤ U) (hb : ∀ i, rational (b i) ≤ U) :
    (liftRows (table A b)).2 ≤ 2+U*(3*(n*U+U+6)) := by
  have aux (l : List (Fin m)) :
      (liftRows (rows A b l)).2 ≤ 2+l.length*(3*(n*U+U+6)) := by
    induction l with
    | nil => simp [liftRows,rows]
    | cons i l ih =>
      rw [List.length_cons,Nat.succ_mul,← add_assoc]
      exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.add_le_add (vec_le (ha i)) (hb i)) _))
  have h := aux (List.finRange m)
  rw [List.length_finRange] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _)

lemma lift_width {U : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (ha : ∀ i j, rational (A i j) ≤ U) (hb : ∀ i, rational (b i) ≤ U) :
    ∀ i j, rational (homogenize A b i j) ≤ U+3 := by
  simp only [Fin.forall_fin_succ,homogenize,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,
    Slack.low,Pi.zero_apply,Cell.neg_size]
  have h0 : rational 0 = 2 := by decide
  have h1 : rational 1 = 3 := by decide
  grind

lemma section_ne (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (sectionBody A b).Nonempty := by
  exact ⟨0,(section_mem _ _ _).mpr (by simp [rest,dotProduct])⟩

lemma positive_iff (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {x : Vec (n+1)} {v : ℚ}
    (h : Axis.Correct (sectionBody A b) (Slack.high n) (.finite x v)) :
    0 < v ↔ (rational_matrix_polyhedron A b).Nonempty := by
  have ht (y : V (n+1)) : realVec (Slack.high n) ⬝ᵥ y = y 0 := by
    simp [Slack.high,realVec,dotProduct,Fin.sum_univ_succ]
  have he : (v:ℝ) = realVec x 0 := by rw [h.2,cast_dot,ht]
  constructor
  · intro hv
    have hp : 0 < realVec x 0 := by rw [← he]; exact_mod_cast hv
    refine ⟨(realVec x 0)⁻¹ • rest (realVec x),(mem_rational_matrix_polyhedron _ _ _).mpr ?_⟩
    intro i
    change realVec (A i) ⬝ᵥ _ ≤ (b i:ℝ)
    rw [dotProduct_smul,smul_eq_mul,inv_mul_le_iff₀ hp]
    exact ((section_mem _ _ _).mp h.1.1).1.2 i
  · rintro ⟨z,hz⟩
    obtain ⟨y,hy,hp,_⟩ := include_point hz
    have hu := h.1.2 y hy
    rw [ht,ht,← he] at hu
    exact_mod_cast hp.trans_le hu

end EllipsoidCut.Grid.Guard
