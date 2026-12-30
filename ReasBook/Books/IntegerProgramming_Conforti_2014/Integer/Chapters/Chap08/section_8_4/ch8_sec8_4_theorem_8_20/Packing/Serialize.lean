/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Packing.Matrix

namespace CuttingStockProblem.Cells820.Packing
open BitRun FlatnessBits

/-- Emit each magnitude bit with its marker. The fixed suffix is the
canonical rational denominator one for entries, empty for dimensions. -/
def field (tail : Bits) : Word → Work Bits
  | [] => pure (false::tail)
  | b::bs => do return true::b::(← field tail bs)

def scalar (v : Signed) : Work Bits := do return v.1 :: (← field [true,true,false] v.2)

def serialize (cs : List Column) (rs : List Line) : Work Bits := do
  let h ← count rs
  let n ← count cs
  let b ← expand (fun row => scalar row.2) rs
  let a ← expand (fun row => expand scalar row.1) rs
  let t ← copyOnto b a
  let u ← field t n
  field u h

def pack (a : Source) : Work Bits := do
  let z ← build a
  serialize z.1 z.2

lemma field_eq (n : ℕ) (tail : Bits) : (field tail n.bits).out = natural n ++ tail := by
  unfold natural
  induction n.bits <;> simp_all [field]

lemma scalar_eq (v : ℚ) (hv : v.den = 1) :
    (scalar (reprZ v.num)).out = rational v := by
  simp only [scalar,reprZ,bind_out,pure_out,field_eq,rational,integer,List.cons_append,hv]
  rfl

variable {m : ℕ} (p : CuttingStockProblem m) (q : Job p) (B : ℕ)

lemma matrix_out :
    (expand (fun row : Line => expand scalar row.1) (List.ofFn (denseLine p q B))).out =
      (List.ofFn fun i => coefficients p q B i).flatMap rationals := by
  simp only [expand_spec,List.flatMap_def,List.map_ofFn,Function.comp_def,denseLine,rationals]
  have h (i j) := scalar_eq _ ((integral p q B i).1 j)
  simp only [h]

lemma rhs_out :
    (expand (fun row : Line => scalar row.2) (List.ofFn (denseLine p q B))).out =
      rationals (bounds p q B) := by
  simp only [expand_spec,List.flatMap_def,List.map_ofFn,Function.comp_def,denseLine,rationals]
  have h (i) := scalar_eq _ (integral p q B i).2
  simp only [h]

theorem pack_eq : (pack (source p q B)).out = payload p q B := by
  simp only [pack,bind_out,build_eq,serialize,count_ok,order_length,List.length_ofFn,
    matrix_out,rhs_out,copy_spec,field_eq]
  simp only [payload,system,List.append_assoc,coefficients,bounds,height]

/-- A fixed relay on the existing bit machine. Each input bit takes
one pop and one emit. A final empty pop and halt terminate the transfer. -/
def relay : Program := [.pop false 3 1 2, .emit false 0, .emit true 0, .halt]

lemma relay_aux (xs acc : Bits) :
    FlatnessBits.execute relay (2*xs.length+2) { left := xs, written := acc } =
    some (acc.reverse ++ xs,2*xs.length+2) := by
  induction xs generalizing acc with
  | nil => simp [FlatnessBits.execute,relay,advance]
  | cons b xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+2 = 2*xs.length+2+1+1 by omega]
    specialize ih (b::acc)
    cases b <;> simp [FlatnessBits.execute,relay,advance] at ih ⊢ <;> simp [ih]

theorem relay_ok (xs : Bits) :
    FlatnessBits.run relay xs (2*xs.length+2) = some (xs,2*xs.length+2) := by
  simpa [FlatnessBits.run] using relay_aux xs []

def transfer : Bits → Work Bits
  | [] => ⟨[],2⟩
  | b::xs => do return b :: (← transfer xs)

/-- The copy traversal implements exactly the step count and output
of the relay without needing its length as a fuel argument. -/
theorem transfer_spec (xs : Bits) :
    (transfer xs).out = xs ∧ (transfer xs).steps = 2*xs.length+2 ∧
    FlatnessBits.run relay xs (transfer xs).steps =
      some ((transfer xs).out,(transfer xs).steps) := by
  have h : (transfer xs).out = xs ∧ (transfer xs).steps = 2*xs.length+2 := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons b xs ih => simp [transfer,ih.1,ih.2]; omega
  exact ⟨h.1,h.2,by rw [h.1,h.2]; exact relay_ok xs⟩

def send (a : Source) : Work Bits := do transfer (← pack a)

theorem send_eq : (send (source p q B)).out = payload p q B := by
  rw [send,bind_out,pack_eq]
  exact (transfer_spec _).1

theorem send_steps : (send (source p q B)).steps =
    (pack (source p q B)).steps + (2*(payload p q B).length+2) + 1 := by
  rw [send,bind_steps,pack_eq,(transfer_spec _).2.1]

end CuttingStockProblem.Cells820.Packing
