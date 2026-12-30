/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.Stream
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TotalRun

/-! Adjacent exchange of two signed, variable-length fields in row-major
storage. The scratch stack holds the reversed first field until the second
has been emitted. Addresses in each block are relative to the prefix. -/
namespace FlatnessBits.SwapField
open Stream

def state (pc : ℕ) (l r acc : Bits) : Config := ⟨pc,l,r,acc.reverse⟩

def Pass (f : Block) (x r s y : Bits) (t : ℕ) : Prop :=
  ∀ (pre post : Program) (tail acc out : Bits) (fuel cost : ℕ),
    let p := pre ++ f pre.length ++ post
    execute p fuel (state (pre.length + (f pre.length).length) tail s (acc ++ y)) =
        some (out,cost) →
      execute p (fuel+t) (state pre.length (x ++ tail) r acc) = some (out,cost+t)

theorem Pass.seq {f g : Block} {x r s y z w u : Bits} {t v : ℕ}
    (hf : Pass f x r s y t) (hg : Pass g z s w u v) :
    Pass (f ⊙ₛ g) (x ++ z) r w (y ++ u) (t+v) := by
  intro pre post tail acc out fuel cost p h
  have h₂ := hg (pre ++ f pre.length) post tail (acc ++ y) out fuel cost
  have h₁ := hf pre (g (pre.length + (f pre.length).length) ++ post) (z ++ tail) acc out
    (fuel + v) (cost + v)
  simp only [p,seqB,List.length_append,List.append_assoc,Nat.add_assoc] at *
  rw [Nat.add_comm t v]
  exact h₁ (h₂ h)

def saveBit : Block := fun k ↦
  [.pop false (k+3) (k+1) (k+2),.push true false (k+3),.push true true (k+3)]

def saveNat : Block := fun k ↦
  [.pop false (k+6) (k+5) (k+1),.push true true (k+2),
   .pop false (k+6) (k+3) (k+4),.push true false k,.push true true k,.push true false (k+6)]

theorem saved_bit (b : Bool) (r : Bits) : Pass saveBit [b] r (b::r) [] 2 := by
  intro pre post tail acc out fuel cost p h
  cases b <;> simp [p,state,saveBit,List.append_assoc,execute,advance] at h ⊢ <;> rw [h] <;> rfl

theorem saved_nat (n : ℕ) (r : Bits) :
    Pass saveNat (natural n) r ((natural n).reverse ++ r) [] (2*(natural n).length) := by
  induction n using Nat.binaryRec' generalizing r with
  | zero =>
    intro pre post tail acc out fuel cost p h
    simp [natural,p,state,saveNat,List.append_assoc,execute,advance] at h ⊢
    rw [h]; rfl
  | bit b n hb ih =>
    rw [show natural (Nat.bit b n) = true :: b :: natural n by
      simp [natural, Nat.bits_append_bit n b hb]]
    intro pre post tail acc out fuel cost p h
    have e := ih (b::true::r) pre post tail acc out fuel cost (by
      simpa [p,List.reverse_cons,List.append_assoc] using h)
    rw [List.length_cons,List.length_cons,show 2*((natural n).length+1+1) =
      2*(natural n).length+4 by omega,← Nat.add_assoc,← Nat.add_assoc]
    cases b <;> simp [p,state,saveNat,List.append_assoc,execute,advance] at e ⊢
    all_goals rw [e]; rfl

def save := saveBit ⊙ₛ saveNat
def echo := copyBit ⊙ₛ copyNat

theorem saved (a : ℤ) :
    Pass save (integer a) [] (integer a).reverse [] (2*(integer a).length) := by
  simpa [save,integer,List.reverse_cons,Nat.mul_add,Nat.add_comm] using
    (saved_bit (decide (a < 0)) []).seq (saved_nat a.natAbs _)

theorem echoed_bit (b : Bool) (r : Bits) : Pass copyBit [b] r r [b] 2 := by
  intro pre post tail acc out fuel cost p h
  cases b <;> simp [p,state,copyBit,List.append_assoc,execute,advance] at h ⊢ <;> rw [h] <;> rfl

theorem echoed_nat (n : ℕ) (r : Bits) :
    Pass copyNat (natural n) r r (natural n) (2*(natural n).length) := by
  induction n using Nat.binaryRec' with
  | zero =>
    intro pre post tail acc out fuel cost p h
    simp [natural,p,state,copyNat,List.append_assoc,execute,advance] at h ⊢
    rw [h]; rfl
  | bit b n hb ih =>
    rw [show natural (Nat.bit b n) = true :: b :: natural n by
      simp [natural, Nat.bits_append_bit n b hb]]
    intro pre post tail acc out fuel cost p h
    have e := ih pre post tail (acc ++ [true,b]) out fuel cost (by simpa [p] using h)
    rw [List.length_cons,List.length_cons,show 2*((natural n).length+1+1) =
      2*(natural n).length+4 by omega,← Nat.add_assoc,← Nat.add_assoc]
    cases b <;> simp [p,state,copyNat,List.append_assoc,execute,advance] at e ⊢
    all_goals rw [e]; rfl

theorem echoed (a : ℤ) (r : Bits) :
    Pass echo (integer a) r r (integer a) (2*(integer a).length) := by
  simpa [echo,integer,Nat.mul_add,Nat.add_comm] using
    (echoed_bit (decide (a < 0)) r).seq (echoed_nat a.natAbs r)

def restore : Block := fun k ↦
  [.pop true (k+3) (k+1) (k+2),.push false false k,.push false true k]

theorem restored (pre post : Program) (r tail acc out : Bits) (fuel cost : ℕ)
    (h : execute (pre ++ restore pre.length ++ post) fuel
      (state (pre.length + 3) (r.reverse ++ tail) [] acc) = some (out,cost)) :
    execute (pre ++ restore pre.length ++ post) (fuel+(2*r.length+1))
      (state pre.length tail r acc) = some (out,cost+(2*r.length+1)) := by
  induction r generalizing tail with
  | nil =>
    simp [state,restore,List.append_assoc,execute,advance] at h ⊢
    rw [h]; rfl
  | cons b r ih =>
    have e := ih (b::tail) (by simpa [List.reverse_cons,List.append_assoc] using h)
    have ar (k : ℕ) : k+(2*(r.length+1)+1) = k+(2*r.length+1)+2 := by omega
    simp only [List.length_cons,ar]
    cases b <;> simp [state,restore,List.append_assoc,execute,advance] at e ⊢
    all_goals rw [e]; rfl

theorem flushed (a : ℤ) :
    Pass (restore ⊙ₛ echo) [] (integer a).reverse [] (integer a)
      (4*(integer a).length+1) := by
  intro pre post tail acc out fuel cost p h
  have hs : (restore pre.length).length = 3 := rfl
  have e := echoed a [] (pre ++ restore pre.length) post tail acc out fuel cost
    (by simpa [p,seqB,List.length_append,List.append_assoc,Nat.add_assoc] using h)
  have he := restored pre (echo (pre.length + 3) ++ post) (integer a).reverse
    tail acc out (fuel + 2*(integer a).length) (cost + 2*(integer a).length)
    (by simpa only [List.reverse_reverse,List.append_assoc,List.length_append,hs] using e)
  simp only [p,seqB,hs,List.append_assoc,List.nil_append,List.length_reverse] at he ⊢
  have ar (k : ℕ) : k+(4*(integer a).length+1) = k+2*(integer a).length+(2*(integer a).length+1) := by omega
  rw [ar,ar]; exact he

def pair := save ⊙ₛ echo ⊙ₛ restore ⊙ₛ echo

theorem exchanged (a b : ℤ) :
    Pass pair (integer a ++ integer b) [] [] (integer b ++ integer a)
      (6*(integer a).length + 2*(integer b).length + 1) := by
  have h := (saved a).seq ((echoed b _).seq (flushed a))
  rw [List.append_nil,List.nil_append] at h
  rw [show 6*(integer a).length + 2*(integer b).length + 1 =
    2*(integer a).length + (2*(integer b).length + (4*(integer a).length + 1)) by omega]
  exact h

theorem complete {f : Block} {x y : Bits} {t : ℕ} (h : Pass f x [] [] y t) (tail : Bits) :
    run (program f) (x ++ tail) (1+t) = some (y,1+t) := by
  have e := h [] [.halt] tail [] y 1 1 (by simp [state,execute,advance])
  simpa [run,program,state] using e

end FlatnessBits.SwapField
