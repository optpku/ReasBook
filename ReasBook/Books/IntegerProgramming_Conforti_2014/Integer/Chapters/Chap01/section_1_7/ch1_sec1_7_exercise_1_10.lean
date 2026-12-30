/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_11

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_18

/-! Exercise 1.10(i), graph isomorphism. The supplied tables are plain
functions in both directions. Invertibility and preservation and reflection
of adjacency are all tested. -/
namespace ChapterOneCheck.GraphIso
open Polynomial

abbrev Input := Graph × Graph

def bits (i : Input) := graphBits i.1.n + graphBits i.2.n

def Isomorphic (i : Input) := Nonempty (i.1.simple ≃g i.2.simple)

abbrev Witness (i : Input) :=
  (Fin i.1.n → Fin i.2.n) × (Fin i.2.n → Fin i.1.n)

def length (i : Input) :=
  i.1.n * (i.2.n.size+1) + i.2.n * (i.1.n.size+1)

/-- A round trip reads two addressed labels and compares the result.
The pair test reads two labels and two adjacency bits at their addresses.
W is enough for either vertex label including an empty-graph header. -/
def verify (i : Input) (w : Witness i) : Test :=
  let W := i.1.n.size + i.2.n.size + 1
  let p := every fun a => (decide (w.2 (w.1 a) = a),5*W+1)
  let q := every fun b => (decide (w.1 (w.2 b) = b),5*W+1)
  let r := every fun a => every fun b =>
    (decide (i.2.adj (w.1 a) (w.1 b) = i.1.adj a b),8*W+3)
  (p.1 && q.1 && r.1,p.2+q.2+r.2+2)

lemma spec (i : Input) : Isomorphic i ↔ ∃ w, (verify i w).1 = true := by
  simp only [verify, Bool.and_eq_true, every_spec, decide_eq_true_eq]
  constructor
  · rintro ⟨e⟩
    refine ⟨(e,e.symm), ⟨fun _ => e.symm_apply_apply _, fun _ => e.apply_symm_apply _⟩, ?_⟩
    intro a b
    have h : i.2.adj (e a) (e b) = true ↔ i.1.adj a b = true := e.map_adj_iff
    exact Bool.eq_iff_iff.mpr h
  · rintro ⟨⟨f,g⟩,⟨p,q⟩,r⟩
    refine ⟨⟨⟨f,g,p,q⟩,?_⟩⟩
    intro a b
    exact Bool.eq_iff_iff.mp (r a b)

lemma time (i : Input) (w : Witness i) :
    (verify i w).2 ≤
      (2*(X*(5*(X+1)+1+X+2)+1)+(X*(X*(8*(X+1)+3+X+2)+1+X+2)+1)+2 :
        Polynomial ℕ).eval (bits i + length i) := by
  let s := bits i + length i
  have hn : i.1.n ≤ s := by have := vertices i.1.n; unfold s bits; omega
  have hm : i.2.n ≤ s := by have := vertices i.2.n; unfold s bits; omega
  have hw : i.1.n.size + i.2.n.size + 1 ≤ s+1 := by unfold s bits graphBits; omega
  have hu := (size_le _).trans hn
  have hv := (size_le _).trans hm
  let W := i.1.n.size + i.2.n.size + 1
  have p := (every_cost (p := fun a => (decide (w.2 (w.1 a) = a),5*W+1))
    (t := 5*(s+1)+1) (by intro a; dsimp [W]; omega)).trans (Nat.add_le_add_right
      (Nat.mul_le_mul hn (show 5*(s+1)+1+i.1.n.size+2 ≤ 5*(s+1)+1+s+2 by omega)) 1)
  have q := (every_cost (p := fun b => (decide (w.1 (w.2 b) = b),5*W+1))
    (t := 5*(s+1)+1) (by intro b; dsimp [W]; omega)).trans (Nat.add_le_add_right
      (Nat.mul_le_mul hm (show 5*(s+1)+1+i.2.n.size+2 ≤ 5*(s+1)+1+s+2 by omega)) 1)
  have r := pair_cost (t := 8*(s+1)+3) (fun a b =>
    (decide (i.2.adj (w.1 a) (w.1 b) = i.1.adj a b),8*W+3)) hn
    (by intro a b; dsimp [W]; omega)
  simp only [verify,eval_mul,eval_add,eval_one,eval_X,eval_ofNat]
  dsimp [s,W] at *
  omega

theorem exercise_1_10_i : (problem bits Isomorphic).inNP := by
  refine np (C := Witness) (fun i _ => length i) verify (X*(X+1)+X*(X+1)) _ ?_ time spec
  intro i _
  have hn : i.1.n ≤ bits i := (vertices _).trans (Nat.le_add_right _ _)
  have hm : i.2.n ≤ bits i := (vertices _).trans (Nat.le_add_left _ _)
  have hu := (size_le _).trans hn
  have hv := (size_le _).trans hm
  simp only [length,eval_add,eval_mul,eval_X,eval_one]
  gcongr

end ChapterOneCheck.GraphIso

/- Exercise 1.10(ii). Both certificate fields are arbitrary bit strings of
the input width. No promise of divisibility is built into their type. -/
namespace ChapterOneCheck.ProductCheck
open Polynomial

structure Input where
  m : ℕ
  n : ℕ
  hm : 0 < m
  hn : 0 < n

def bits (i : Input) := i.m.size + i.n.size + 2
def question (i : Input) : Prop := ∃ d : ℕ, 1 < d ∧ d < i.n ∧ d ∣ i.m

abbrev Field (i : Input) := Fin (2 ^ i.m.size)
abbrev Witness (i : Input) := Field i × Field i
def length (i : Input) := 2 * i.m.size

/-- Read the input and certificate, multiply the two supplied words by
the chapter's shift-and-add routine, then scan three padded comparisons
and combine the three answer bits. The product scan reserves one sign bit. -/
def verify (i : Input) (w : Witness i) : Test :=
  let t := BinaryEuclid.times w.1.val w.2.val
  let a := decide (1 < w.1.val)
  let b := decide (w.1.val < i.n)
  let c := decide (t.1 = (i.m : ℤ))
  (a && b && c, bits i + length i + t.2 +
    i.m.size + (i.m.size + i.n.size) + (2*i.m.size+1) + 2)

theorem verify_iff (i : Input) (w : Witness i) :
    (verify i w).1 = true ↔
      1 < w.1.val ∧ w.1.val < i.n ∧ w.1.val * w.2.val = i.m := by
  simp only [verify, (BinaryEuclid.times_spec w.1.val (w.2.val : ℤ)).1,
    Bool.and_eq_true, decide_eq_true_eq, ← Int.natCast_mul, Int.natCast_inj, and_assoc]

theorem spec (i : Input) : question i ↔ ∃ w, (verify i w).1 = true := by
  constructor
  · rintro ⟨d,hd,hn,⟨e,he⟩⟩
    have left := Nat.le_of_dvd i.hm (show d ∣ i.m from ⟨e,he⟩)
    have right := Nat.le_of_dvd i.hm (show e ∣ i.m from ⟨d,he.trans (Nat.mul_comm _ _)⟩)
    exact ⟨(⟨d,left.trans_lt (Nat.lt_size_self _)⟩,⟨e,right.trans_lt (Nat.lt_size_self _)⟩),
      (verify_iff _ _).2 ⟨hd,hn,he.symm⟩⟩
  · rintro ⟨w,hw⟩
    obtain ⟨ha,hb,hc⟩ := (verify_iff _ _).1 hw
    exact ⟨_,ha,hb,_,hc.symm⟩

theorem time (i : Input) (w : Witness i) :
    (verify i w).2 ≤ ((X+1)*(5*(X+2)) + 4*X+3 : Polynomial ℕ).eval
      (bits i + length i) := by
  have h₁ : w.1.val.size ≤ i.m.size := Nat.size_le.mpr w.1.isLt
  have h₂ : w.2.val.size ≤ i.m.size := Nat.size_le.mpr w.2.isLt
  have ht := (BinaryEuclid.times_spec w.1.val (w.2.val : ℤ)).2
  rw [Int.natAbs_natCast] at ht
  have h : (BinaryEuclid.times w.1.val w.2.val).2 ≤
      (bits i + length i + 1) * (5 * (bits i + length i + 2)) :=
    ht.trans (Nat.mul_le_mul (by unfold bits length; omega)
      (Nat.mul_le_mul_left _ (by unfold bits length; omega)))
  simp only [verify,eval_add,eval_mul,eval_one,eval_X,eval_ofNat]
  unfold bits length at *
  omega

theorem exercise_1_10_ii : (problem bits question).inNP := by
  refine np (C := Witness) (fun i _ => length i) verify (X+X) _ ?_ time spec
  intro i _
  simp only [length,bits,eval_add,eval_X]
  omega

end ChapterOneCheck.ProductCheck
