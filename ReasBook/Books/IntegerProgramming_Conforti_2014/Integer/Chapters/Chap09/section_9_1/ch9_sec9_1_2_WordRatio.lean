/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordReduce
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DenSign

/-! Signed division, with Rat.divInt's zero convention. The reduced fields
are packed using a proof of their invariants. No second gcd is computed. -/
namespace FlatnessBits.WordRatio
open Binary WordReduce Polynomial

def normalize (x y : Bits) : Option (Option Fields × ℕ) := do
  let (p,t) ← DenSign.run x y
  let some (u,v) := p | return (none,t)
  let (f,r) ← WordReduce.run u v
  return (some f,t+r)

def adjust (a b : ℤ) := if b < 0 then -a else a

def charge (w : ℕ) (a b : ℤ) := DenSign.cost w +
  (if b = 0 then 0 else WordReduce.cost w (adjust a b) b.natAbs)

theorem size (a b : ℤ) : EncodingSize.integer (adjust a b) = EncodingSize.integer a := by
  unfold adjust
  split <;> simp [EncodingSize.integer_eq]

theorem raw_spec (w : ℕ) (a b : ℤ) (ha : EncodingSize.integer a ≤ w)
    (hb : EncodingSize.integer b ≤ w) :
    normalize (word w a) (word w b) =
      some ((if b = 0 then none else some (raw w (adjust a b) b.natAbs)),charge w a b) := by
  have h : EncodingSize.integer (adjust a b) ≤ w := by rw [size]; exact ha
  have hw : b.natAbs.size + 1 ≤ w := by rw [EncodingSize.integer_eq] at hb; omega
  rw [normalize,DenSign.execution _ _ _ hb]
  by_cases hz : b = 0
  · simp [hz,charge]
  · have hp := mt Int.natAbs_eq_zero.mp hz
    have e := WordReduce.execution w _ _ h hw hp
    unfold adjust at e
    simp only [if_neg hz,Option.bind_eq_bind,Option.bind_some,e]
    simp [charge,adjust,hz]

def Good (r : Option (Option Fields × ℕ)) : Prop :=
  ∀ f t, r = some (some f,t) → Valid f

def Fits (x y : Bits) : Prop :=
  ∃ (w : ℕ) (a b : ℤ), x = word w a ∧ y = word w b ∧
    EncodingSize.integer a ≤ w ∧ EncodingSize.integer b ≤ w

theorem invariant {x y : Bits} (h : Fits x y) : Good (normalize x y) := by
  obtain ⟨w,a,b,rfl,rfl,ha,hb⟩ := h
  intro f t he
  rw [raw_spec w a b ha hb] at he
  by_cases hz : b = 0
  · simp [hz] at he
  rw [if_neg hz] at he
  have eq := Option.some.inj (Prod.mk.inj (Option.some.inj he)).1
  rw [← eq]
  rw [EncodingSize.integer_eq] at hb
  exact valid w _ _ (by rw [size]; exact ha) (by omega) (mt Int.natAbs_eq_zero.mp hz)

def finish (r : Option (Option Fields × ℕ)) (h : Good r) : Option (ℚ × ℕ) :=
  match r with
  | none => none
  | some (none,t) => some (0,t)
  | some (some f,t) => some (pack f (h f t rfl),t)

def run (x y : Bits) (h : Fits x y) : Option (ℚ × ℕ) :=
  finish (normalize x y) (invariant h)

theorem execution (w : ℕ) (a b : ℤ) (ha : EncodingSize.integer a ≤ w)
    (hb : EncodingSize.integer b ≤ w) (h : Fits (word w a) (word w b)) :
    run (word w a) (word w b) h = some (Rat.divInt a b,charge w a b) := by
  suffices ∀ g : Good (normalize (word w a) (word w b)),
      finish _ g = some (Rat.divInt a b,charge w a b) from this (invariant h)
  rw [raw_spec w a b ha hb]
  by_cases hz : b = 0
  · subst b
    simp [finish]
  · rw [if_neg hz]
    intro g
    rw [finish,pack_spec w _ _ (by rw [size]; exact ha)
      (by rw [EncodingSize.integer_eq] at hb; omega) (mt Int.natAbs_eq_zero.mp hz)]
    rw [adjust, DenSign.value]

noncomputable def limit : Polynomial ℕ := 6*X+10 + WordReduce.limit

theorem bound (w : ℕ) (a b : ℤ) (hb : EncodingSize.integer b ≤ w) :
    charge w a b ≤ limit.eval w := by
  simp only [charge,limit,eval_add,eval_mul,eval_X,eval_ofNat,DenSign.cost]
  apply Nat.add_le_add_left
  split
  · exact Nat.zero_le _
  · rw [EncodingSize.integer_eq] at hb
    exact WordReduce.bound _ _ _ (by omega)

end FlatnessBits.WordRatio
