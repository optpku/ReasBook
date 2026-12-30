/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.BitMachine

/-! Finite code blocks for reading and writing the self-delimiting encodings.
The postcondition threads the actual continuation through the interpreter. -/
namespace FlatnessBits.Stream

abbrev Block := ℕ → Program

def seqB (f g : Block) : Block := fun k ↦ f k ++ g (k + (f k).length)
infixr:65 " ⊙ₛ " => seqB

def state (pc : ℕ) (input out : Bits) : Config :=
  { pc, left := input, written := out.reverse }

/-- Consume exactly x and emit y, at one instruction per bit. -/
def Reads (f : Block) (x y : Bits) : Prop :=
  ∀ (pre post : Program) (tail acc out : Bits) (fuel cost : ℕ),
    let p := pre ++ f pre.length ++ post
    execute p fuel (state (pre.length + (f pre.length).length) tail (acc ++ y)) =
      some (out, cost) →
    execute p (fuel + x.length + y.length) (state pre.length (x ++ tail) acc) =
      some (out, cost + x.length + y.length)

theorem Reads.seq {f g : Block} {x y u v : Bits} (hf : Reads f x y) (hg : Reads g u v) :
    Reads (f ⊙ₛ g) (x ++ u) (y ++ v) := by
  intro pre post tail acc out fuel cost p h
  have h₂ := hg (pre ++ f pre.length) post tail (acc ++ y) out fuel cost
  have h₁ := hf pre (g (pre.length + (f pre.length).length) ++ post) (u ++ tail) acc out
    (fuel + u.length + v.length) (cost + u.length + v.length)
  simp only [p,seqB,List.length_append,List.append_assoc, Nat.add_assoc] at *
  specialize h₁ (h₂ h)
  convert h₁ using 2 <;> congr 1 <;> omega

def nilB : Block := fun _ ↦ []
theorem empty : Reads nilB [] [] := by
  intro pre post tail acc out fuel cost p h
  simpa [nilB] using h

def dropBit : Block := fun k ↦ [.pop false (k+1) (k+1) (k+1)]
def emitBit (b : Bool) : Block := fun k ↦ [.emit b (k+1)]
def copyBit : Block := fun k ↦ [.pop false (k+3) (k+1) (k+2),
  .emit false (k+3), .emit true (k+3)]
def skipNat : Block := fun k ↦ [.pop false (k+2) (k+2) (k+1), .pop false k k k]
def copyNat : Block := fun k ↦ [.pop false (k+6) (k+5) (k+1), .emit true (k+2),
  .pop false (k+6) (k+3) (k+4), .emit false k, .emit true k, .emit false (k+6)]


theorem drop_bit (b : Bool) : Reads dropBit [b] [] := by
  intro pre post tail acc out fuel cost p h
  cases b <;> simp [p, state, dropBit, List.append_assoc, execute, advance] at h ⊢ <;> rw [h] <;> rfl

theorem emit_bit (b : Bool) : Reads (emitBit b) [] [b] := by
  intro pre post tail acc out fuel cost p h
  simp [p, state, emitBit, List.append_assoc, execute, advance] at h ⊢; rw [h]; rfl

theorem copy_bit (b : Bool) : Reads copyBit [b] [b] := by
  intro pre post tail acc out fuel cost p h
  cases b <;> simp [p, state, copyBit, List.append_assoc, execute, advance] at *
  all_goals rw [h]; rfl

theorem skip_nat (n : ℕ) : Reads skipNat (natural n) [] := by
  induction n using Nat.binaryRec' with
  | zero =>
    intro pre post tail acc out fuel cost p h
    simp [natural,p,state,skipNat,List.append_assoc,execute,advance] at h ⊢; rw [h]; rfl
  | bit b n hb ih =>
    rw [show natural (Nat.bit b n) = true :: b :: natural n by
      simp [natural, Nat.bits_append_bit n b hb]]
    intro pre post tail acc out fuel cost p h
    have e := ih pre post tail acc out fuel cost h
    cases b <;> simp [p,state,skipNat,List.append_assoc,execute,advance,
      ← Nat.add_assoc, List.getElem?_append_right] at e ⊢
    all_goals rw [e]; rfl

theorem copy_nat (n : ℕ) : Reads copyNat (natural n) (natural n) := by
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
    have ar (k m : ℕ) : k + (m + 1 + 1) + (m + 1 + 1) = k + m + m + 1 + 1 + 1 + 1 := by omega
    simp only [List.length_cons, ar]
    cases b <;> simp [p,state,copyNat,List.append_assoc,execute,advance] at e ⊢
    all_goals rw [e]; rfl

def repeatB (f : Block) : ℕ → Block
  | 0 => nilB
  | n+1 => f ⊙ₛ repeatB f n

def write : Bits → Block
  | [] => nilB
  | b :: bs => emitBit b ⊙ₛ write bs

theorem writes (xs : Bits) : Reads (write xs) [] xs := by
  induction xs with
  | nil => exact empty
  | cons b bs ih => exact (emit_bit b).seq ih

theorem drops (xs : Bits) : Reads (repeatB dropBit xs.length) xs [] := by
  induction xs with
  | nil => exact empty
  | cons b bs ih => exact (drop_bit b).seq ih

theorem mapReads {α : Type} {f : Block} {a b : α → Bits}
    (h : ∀ x, Reads f (a x) (b x)) (xs : List α) :
    Reads (repeatB f xs.length) (xs.flatMap a) (xs.flatMap b) := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => exact (h x).seq ih

def skipQ : Block := dropBit ⊙ₛ skipNat ⊙ₛ skipNat

theorem skip_q (q : ℚ) : Reads skipQ (rational q) [] :=
  (drop_bit _).seq ((skip_nat _).seq (skip_nat _))

def skipData (m n : ℕ) : Block :=
  skipNat ⊙ₛ skipNat ⊙ₛ repeatB (repeatB skipQ n) m

def data {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : Bits :=
  natural m ++ natural n ++ (List.ofFn (fun i => A i)).flatMap rationals

private theorem flat_nil {α : Type} (xs : List α) : xs.flatMap (fun _ ↦ ([] : Bits)) = [] := by
  induction xs <;> simp_all

theorem skip_data {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    Reads (skipData m n) (data A) [] := by
  have row (v : Fin n → ℚ) : Reads (repeatB skipQ n) (rationals v) [] := by
    simpa [rationals,flat_nil] using mapReads (b := fun _ ↦ []) skip_q (List.ofFn v)
  simpa [skipData,data,flat_nil] using (skip_nat m).seq ((skip_nat n).seq
    (mapReads (b := fun _ ↦ []) row (List.ofFn (fun i ↦ A i))))

def program (f : Block) : Program := f 0 ++ [.halt]

theorem Reads.exact_run {f : Block} {x y : Bits} (h : Reads f x y) (tail : Bits) :
    run (program f) (x ++ tail) (1 + x.length + y.length) =
      some (y, 1 + x.length + y.length) := by
  have e := h [] [.halt] tail [] y 1 1 (by simp [state, execute, advance])
  simpa [run,program,state] using e

end FlatnessBits.Stream
