/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionOps

/-! One long-division digit. Reuse both entry points of the shift code.
The trial difference is in [-d,d), even when the unsigned partial dividend
does not fit in the signed range. -/
namespace FlatnessBits.DivisionDigit
open Binary FractionOps

def shift (p : Bool) (xs : Bits) :=
  execute doubleCode (doubleCost xs.length) ⟨if p then 1 else 0,xs,[],[]⟩

private theorem shift_aux (w : ℕ) (z : ℤ) (p : Bool) (acc : Bits) :
    execute doubleCode (doubleCost w) ⟨if p then 1 else 0,word w z,[],acc⟩ =
      some (acc.reverse ++ word w (2*z + if p then 1 else 0),doubleCost w) := by
  induction w generalizing z p acc with
  | zero => cases p <;> simp [doubleCost,word,execute,doubleCode,advance]
  | succ w ih =>
    have hl : low (2*z + if p then 1 else 0) = p := by cases p <;> simp [low]
    have hh : (2*z + if p then 1 else 0) / 2 = z := by cases p <;> simp; omega
    have he : 2*(z/2) + (if low z then (1 : ℤ) else 0) = z := by
      simp only [low,decide_eq_true_eq]
      split <;> omega
    have h := ih (z/2) (low z) (p :: acc)
    rw [he,List.reverse_cons,List.append_assoc,List.singleton_append] at h
    rw [word,word,hl,hh,show doubleCost (w+1) = doubleCost w + 2 by unfold doubleCost; omega]
    cases p <;> cases hb : low z <;>
      simp only [hb] at h <;> simp [execute,doubleCode,advance] at h ⊢ <;> simp [h]

theorem shift_spec (w : ℕ) (z : ℤ) (p : Bool) :
    shift p (word w z) = some (word w (2*z + if p then 1 else 0),doubleCost w) := by
  simpa [shift] using shift_aux w z p []

def digit (negD : Bits) (p : Bool) (rem : Bits) : Option (Bool × Bits × ℕ) := do
  let (y,t) ← shift p rem
  let (x,u) ← plus y negD
  let ([ok],s) ← SignBit.test x | none
  return (ok,if ok then x else y,t+u+s)

def cost (w : ℕ) := doubleCost w + plusCost w + (w+3)

def bring (r : ℕ) (p : Bool) := 2*r + if p then 1 else 0

theorem execution (w d r : ℕ) (p : Bool) (hd : d.size + 1 ≤ w) (hr : r < d) :
    digit (word w (-(d : ℤ))) p (word w r) =
      some (decide (d ≤ bring r p),word w (↑(bring r p % d) : ℤ),cost w) := by
  let a := bring r p
  have ha : a < d + d := by unfold a bring; split <;> omega
  have hsub : EncodingSize.integer ((a : ℤ) + -(d : ℤ)) ≤ w := by
    rw [EncodingSize.integer_eq]
    have h := Nat.size_le_size (show ((a : ℤ) + -(d : ℤ)).natAbs ≤ d by omega)
    omega
  have hcast : 2*(r : ℤ) + (if p then 1 else 0) = (a : ℤ) := by
    unfold a bring
    split <;> simp
  simp only [digit,shift_spec,hcast,Option.bind_eq_bind,Option.bind_some,plus_spec,
    SignBit.test_word _ _ hsub,decide_eq_true_eq]
  by_cases h : d ≤ a
  · have e : a % d = a-d := by rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]
    have eq : (a : ℤ) + -(d : ℤ) = ↑(a % d) := by rw [e]; omega
    change _ = some (decide (d ≤ a),word w (↑(a % d) : ℤ),cost w)
    simp only [h,decide_true,eq,cost]
    rfl
  · have e : a % d = a := Nat.mod_eq_of_lt (by omega)
    have h' : ¬ 0 ≤ (a : ℤ) + -(d : ℤ) := by omega
    change _ = some (decide (d ≤ a),word w (↑(a % d) : ℤ),cost w)
    simp [h',h,e,cost]

end FlatnessBits.DivisionDigit
