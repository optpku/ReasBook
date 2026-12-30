/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_18
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_theorem_1_10

/-! Remark 1.13, one-row case. Compact instructions represent individual
elementary column matrices. Euclidean division produces the coefficient
for an addition, followed by one swap. -/
namespace RowHermite
open Matrix BinaryEuclid

inductive Op (n : ℕ) where
  | neg (i : Fin (n+1))
  | swap (j : Fin n)
  | sub (j : Fin n) (q : ℕ)
  deriving Repr

variable {n : ℕ}
abbrev Row (n : ℕ) := Matrix (Fin 1) (Fin (n+1)) ℚ

def matrix : Op n → Matrix (Fin (n+1)) (Fin (n+1)) ℤ
  | .neg i => columnNegMatrix i
  | .swap j => columnSwapMatrix 0 j.succ
  | .sub j q => columnAddMatrix j.succ 0 (-(q:ℤ))

lemma elementary (o : Op n) : (matrix o).IsElementaryUnimodularColumnMatrix := by
  cases o with
  | neg i => exact .inr (.inl ⟨i,rfl⟩)
  | swap j => exact .inl ⟨_,_,(Fin.succ_ne_zero j).symm,rfl⟩
  | sub j q => exact .inr (.inr ⟨_,_,_,Fin.succ_ne_zero j,rfl⟩)

def act (A : Row n) (o : Op n) := A * (matrix o).map (Int.castRingHom ℚ)
def play (A : Row n) (l : List (Op n)) := l.foldl act A

lemma neg (A : Row n) (i k : Fin (n+1)) :
    act A (.neg i) 0 k = if k = i then - A 0 k else A 0 k := by
  by_cases h : k = i <;> simp [act,matrix,columnNegMatrix,Matrix.mul_apply,h]

lemma swap (A : Row n) (j : Fin n) (k : Fin (n+1)) :
    act A (.swap j) 0 k = A 0 (Equiv.swap 0 j.succ k) := by
  simp only [act,matrix,columnSwapMatrix,Matrix.map_swap,Matrix.mul_apply_eq_vecMul,vecMul_swap]
  rfl

lemma sub (A : Row n) (j : Fin n) (q : ℕ) (k : Fin (n+1)) :
    act A (.sub j q) 0 k = if k = 0 then A 0 k - q * A 0 j.succ else A 0 k := by
  have hmap : (matrix (.sub j q)).map (Int.castRingHom ℚ) =
      1 + Matrix.single j.succ 0 (-(q:ℚ)) := by
    ext u v
    simp [matrix,columnAddMatrix,transvection,Matrix.one_apply,Matrix.single_apply]
  rw [act,hmap,Matrix.mul_add,Matrix.mul_one,Matrix.mul_single_eq_updateCol_zero]
  by_cases h : k = 0 <;> simp [h, sub_eq_add_neg,mul_comm]

structure Result (n : ℕ) where
  g : ℕ
  ops : List (Op n)
  cost : ℕ
  deriving Repr

def pair (j : Fin n) (a b : ℕ) : Result n :=
  if hb : b = 0 then ⟨a,[],4*(a.size+2)⟩ else
    let p := divide a b
    let z := pair j b p.r
    ⟨z.g,.sub j p.q :: .swap j :: z.ops,
      z.cost + p.cost + 4*(a.size+b.size+2)⟩
termination_by b
decreasing_by exact (divide_spec a b (Nat.pos_of_ne_zero hb)).2.1

lemma pair_spec (j : Fin n) (a b : ℕ) (A : Row n) (d : ℚ)
    (ha : A 0 0 = a / d) (hb : A 0 j.succ = b / d) :
    let z := pair j a b
    play A z.ops 0 0 = z.g / d ∧ play A z.ops 0 j.succ = 0 ∧
      ∀ k : Fin n, k ≠ j → play A z.ops 0 k.succ = A 0 k.succ := by
  rw [pair]
  split
  · subst b
    simp [play,ha,hb]
  next h =>
    let p := divide a b
    obtain ⟨eq,hr,_⟩ := divide_spec a b (Nat.pos_of_ne_zero h)
    let B := act (act A (.sub j p.q)) (.swap j)
    have h₁ : B 0 0 = b / d := by simp [B,swap,sub,hb]
    have h₂ : B 0 j.succ = p.r / d := by
      simp only [B,swap,Equiv.swap_apply_right,sub,if_true,ha,hb]
      have e : (a : ℚ) = (b:ℚ)*p.q+p.r := by exact_mod_cast eq
      rw [e]; ring
    obtain ⟨hu,hv,hw⟩ := pair_spec j b p.r B d h₁ h₂
    refine ⟨hu,hv,fun k hk => (hw k hk).trans ?_⟩
    simp [B,swap,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k)
      (show k.succ ≠ j.succ by simpa using hk),sub]
termination_by b
decreasing_by exact hr

lemma pair_stats (j : Fin n) (a b : ℕ) :
    let z := pair j a b
    z.cost = (run false a b).cost ∧ z.ops.length ≤ z.cost ∧ z.g ≤ max a b := by
  rw [pair,run]
  split
  · simp
  next h =>
    let p := divide a b
    have hr : p.r < b := (divide_spec a b (Nat.pos_of_ne_zero h)).2.1
    obtain ⟨hc,hl,hg⟩ := pair_stats j b p.r
    dsimp only [p] at *
    exact ⟨by simp [hc],by simp only [List.length_cons]; omega,by omega⟩
termination_by b
decreasing_by exact hr

lemma pair_cost (j : Fin n) (a b t : ℕ) (ha : a.size ≤ t) (hb : b.size ≤ t) :
    (pair j a b).cost ≤ budget (2*t) + (t+1)*(8*(2*t+2)) + 4*(2*t+2) := by
  rw [(pair_stats j a b).1,run]
  split
  · dsimp; omega
  next h =>
    have hpos := Nat.pos_of_ne_zero h
    obtain ⟨_,hr,hd⟩ := divide_spec a b hpos
    have hc := (run_spec false b (divide a b).r hpos hr.le).2.2.2
    have hsize := Nat.size_le_size hr.le
    have hs : b.size + (divide a b).r.size ≤ 2*t := by omega
    dsimp only
    apply Nat.add_le_add _ (by omega)
    apply Nat.add_le_add
    · apply hc.trans
      unfold budget
      gcongr
    · apply hd.trans
      gcongr; omega

lemma pair_zero (j : Fin n) (a b : ℕ) (h : (pair j a b).g = 0) : a = 0 ∧ b = 0 := by
  rw [pair] at h
  split at h
  · exact ⟨h,by assumption⟩
  next hb =>
    have hr := (divide_spec a b (Nat.pos_of_ne_zero hb)).2.1
    exact (hb (pair_zero j b (divide a b).r h).1).elim
termination_by b
decreasing_by exact hr

end RowHermite
