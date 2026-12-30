/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SystemFrames
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReadDigits

/-! A framed ellipsoid may contain arbitrary bits, including trailing
zeros. Use the digit reader before folding any payload to a number. -/
namespace FlatnessBits.ResidualFrame
open ReadDigits Binary

def pack (e : Option Bits) : Bits :=
  e.isSome :: frame (e.getD [])

theorem length (e : Option Bits) : (pack e).length = 2*e.elim 0 List.length + 2 := by
  cases e <;> simp [pack,SystemFrames.frame_length]

private def tick (r : Option (Bits × Bits × ℕ)) := do
  let (a,b,c) ← r
  return (a,b,c+1)

theorem payload (xs tail acc : Bits) (f : ℕ) (hf : 3 * xs.length + 2 ≤ f) :
    trace code f ⟨3,frame xs ++ tail,[],acc⟩ =
      some (acc.reverse ++ xs,tail,3 * xs.length+2) := by
  induction xs generalizing f acc with
  | nil =>
    simp only [List.length_nil] at hf
    obtain ⟨g,hg⟩ : ∃ g, f = g + 2 := ⟨f-2,by omega⟩
    rw [hg,List.append_nil]
    rfl
  | cons b xs ih =>
    rw [List.length_cons] at hf
    obtain ⟨g,hg⟩ : ∃ g, f = g + 3 := ⟨f-3,by omega⟩
    have he : trace code (g+3) ⟨3,true :: b :: (frame xs ++ tail),[],acc⟩ =
        tick (tick (tick (trace code g ⟨3,frame xs ++ tail,[],b :: acc⟩))) := by
      cases b <;> rfl
    rw [hg,frame,List.cons_append,List.cons_append,he,ih (b :: acc) g (by omega),
      List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(xs.length+1)+2 = 3 * xs.length+2+3 by omega]
    rfl

def parse (xs : Bits) : Option (Option Bits × Bits × ℕ) := do
  let (b :: ys,tail,t) ← trace code (2*xs.length) ⟨0,xs,[],[]⟩ | none
  return (if b then some ys else none,tail,t)

theorem exact (e : Option Bits) (tail : Bits) :
    parse (pack e ++ tail) = some (e,tail,3*e.elim 0 List.length + 4) := by
  let xs := e.getD []
  let g := 2*(frame xs ++ tail).length
  have hg : 3 * xs.length+2 ≤ g := by
    unfold g
    rw [List.length_append,SystemFrames.frame_length]
    omega
  have he (s : Bool) : trace code (g+2) ⟨0,s :: (frame xs ++ tail),[],[]⟩ =
      tick (tick (trace code g ⟨3,frame xs ++ tail,[],[s]⟩)) := by cases s <;> rfl
  rw [parse,pack,List.cons_append,List.length_cons,Nat.mul_succ,he,payload _ _ _ _ hg]
  cases e <;> rfl

end FlatnessBits.ResidualFrame
