/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_12.IntegerVerifier

/-! Exercise 1.12 (iv), the original decision problem. The empty-row
case needs no vector of length n, which could exceed every polynomial
in its binary dimension header. -/
namespace ChapterOneCheck.LP.IntegerSystem
open Matrix EncodingSize Polynomial RationalLinearSystem

def compact (s : Pack) : Pack :=
  if s.sys.m = 0 then ⟨0,0,0,0⟩ else s

lemma compact_spec (s : Pack) : Solvable s ↔ Solvable (compact s) := by
  unfold compact
  split
  next hm =>
    have empty (a : Pack) (h : a.sys.m = 0) : Solvable a :=
      (hasIntegerSolution_iff ..).mpr ⟨0,funext fun i => by have := i.isLt; omega⟩
    exact iff_of_true (empty s hm) (empty _ rfl)
  · rfl

lemma compact_size (s : Pack) : extent (compact s) ≤ 2*(bits s+1) := by
  unfold compact
  split
  · have h : extent (⟨0,0,0,0⟩ : Pack) = 1 := by
      simp [extent,System.bitsOf]
    omega
  next hm =>
    have := (dimension _).trans (row s.sys.A ⟨0,Nat.pos_of_ne_zero hm⟩)
    unfold extent bits System.bitsOf
    omega

/-- Reading the dimensions and selecting the input for the verifier. -/
def prepare (s : Pack) (z : Test) : Test := (z.1,z.2 + bits s + 1)

noncomputable def timePoly : Polynomial ℕ :=
  let t := 2*(X+1)
  let c := 3*(100*(5*t+3+3)^4)+4*t+6
  let a := t*(c+t+2)+1
  a+a+c+(t+1)*((t+1)*(4*t+6))+2+X+1

abbrev Table (k : Pack → ℕ) (p : Polynomial ℕ) (s : Pack) :=
  {w : Fin (k (compact s)) → ℚ // rationalVector w ≤ (p.comp (2*(X+1))).eval (bits s)}

lemma lift_size (s : Pack) (p : Polynomial ℕ) :
    p.eval (extent (compact s)) ≤ (p.comp (2*(X+1))).eval (bits s) := by
  rw [eval_comp]
  apply poly_mono
  simpa using compact_size s

lemma prepared_cost (s : Pack) (z : Test) (l : ℕ)
    (hz : z.2 ≤ work (2*(bits s + l + 1))) :
    (prepare s z).2 ≤ timePoly.eval (bits s+l) := by
  have h := Nat.add_le_add (Nat.add_le_add hz (Nat.le_add_right (bits s) l)) (le_refl 1)
  simpa only [prepare,timePoly,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_ofNat,
    work,cell,QueryBits.bound] using h

theorem exercise_1_12_iv :
    (problem bits Solvable).inNP ∧ (problem bits Solvable).inCoNP := by
  constructor
  · obtain ⟨p,hp⟩ := small_integer
    refine np (C := Table (fun a => a.n) p) (fun _ w => rationalVector w.val)
      (fun s w => prepare s (yes (compact s) w.val)) (p.comp (2*(X+1))) timePoly
      (fun _ w => w.property) ?_ ?_
    · intro s w
      apply prepared_cost s _ (rationalVector w.val)
      have := compact_size s
      exact (cost _ (by omega)).1 _ (by omega)
    · intro s
      rw [compact_spec s]
      constructor
      · intro h
        obtain ⟨x,hx,hl⟩ := hp _ h
        exact ⟨⟨cast x,hl.trans (lift_size s p)⟩,(yes_spec ..).mpr
          ⟨fun _ => Rat.den_intCast _,hx⟩⟩
      · rintro ⟨w,hw⟩
        exact yes_sound _ w.val hw
  · obtain ⟨p,hp⟩ := small_separator
    refine co (C := Table (fun a => a.sys.m) p) (fun _ w => rationalVector w.val)
      (fun s w => prepare s (no (compact s) w.val)) (p.comp (2*(X+1))) timePoly
      (fun _ w => w.property) ?_ ?_
    · intro s w
      apply prepared_cost s _ (rationalVector w.val)
      have := compact_size s
      exact (cost _ (by omega)).2 _ (by omega)
    · intro s
      rw [compact_spec s]
      constructor
      · intro h
        obtain ⟨y,hy,hl⟩ := hp _ h
        exact ⟨⟨y,hl.trans (lift_size s p)⟩,(no_spec ..).mpr hy⟩
      · rintro ⟨w,hw⟩
        exact sound _ w.val ((no_spec ..).mp hw)

end ChapterOneCheck.LP.IntegerSystem
