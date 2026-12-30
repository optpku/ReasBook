/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Writeback.Codec

namespace CuttingStockProblem.Cells820.Writeback
open Binary BitRun

/- The incoming integers are little-endian bit lists. The stock field
supplies a clock of the required length. The program reads a single
source bit (zero on exhaustion) for each clock cell. In particular
it does not compute the value, size or logarithm of an input number. -/
def put (suffix : Word) : Word → Word → Work Word
  | [], _ => pure suffix
  | _::clock, [] => do
    let t ← put suffix clock []
    return false :: t
  | _::clock, b::bs => do
    let t ← put suffix clock bs
    return b :: t

def putFields (clock suffix : Word) : Vec → Work Word
  | [] => pure suffix
  | x::xs => do
    let t ← putFields clock suffix xs
    put t clock x

def writeRows (clock : Word) : BitRun.Rows → Work Word
  | [] => pure []
  | (k,v)::ts => do
    let t ← writeRows clock ts
    putFields clock t (k::v)

/-- Specification only. No conversion via value occurs on the data path. -/
def fixed (clock x : Word) := word clock.length (value x)

lemma put_eq (suffix clock x : Word) :
    put suffix clock x = copyOnto suffix (fixed clock x) := by
  induction clock generalizing x with
  | nil => rfl
  | cons c cs ih =>
    cases x with
    | nil =>
      have h : fixed (c::cs) [] = false :: fixed cs [] := rfl
      rw [h,put,copyOnto,ih]
    | cons b bs =>
      have h : fixed (c::cs) (b::bs) = b :: fixed cs bs := by
        change decide ((b.toNat+2*value bs)%2=1) ::
          word cs.length ((b.toNat+2*value bs)/2) = _
        cases b <;> simp [Nat.add_mul_div_left,fixed]
      rw [h,put,copyOnto,ih]

lemma putFields_eq (clock suffix : Word) (xs : Vec) :
    putFields clock suffix xs = fields suffix (xs.map (fixed clock)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [putFields,ih,List.map_cons,fields,put_eq]

def fixedRow (clock : Word) (r : Row) : Row :=
  (fixed clock r.1,r.2.map (fixed clock))

theorem writeRows_eq (clock : Word) (rs : BitRun.Rows) :
    writeRows clock rs = BitRun.write (rs.map (fixedRow clock)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨k,v⟩ := r
    simp only [writeRows,ih,List.map_cons,fixedRow,BitRun.write,putFields_eq]

variable {m : ℕ} (p : CuttingStockProblem m)

/-- Relate arbitrary binary fields to the actual table. Leading zeros may
vary even between occurrences of the same number. -/
def Represents (t : p.Table) (rs : BitRun.Rows) : Prop :=
  rs.map (fun r => (value r.1,r.2.map value)) =
    t.map (fun e => (e.2,List.ofFn e.1.val))

theorem writeRows_of_rep {t : p.Table} {rs : BitRun.Rows} (hr : Represents p t rs)
    {clock : Word} (hw : clock.length = p.fieldBits) :
    writeRows clock rs = emit p t := by
  rw [writeRows_eq]
  unfold emit rows
  congr 1
  unfold Represents at hr
  have h := congrArg (List.map (fun r : ℕ × List ℕ =>
    (word p.fieldBits r.1,r.2.map (word p.fieldBits)))) hr
  unfold fixedRow row fixed vector
  simpa only [hw,List.map_map,List.map_ofFn,
    Function.comp_def] using h

def reprRows (f : ℕ → Word) (t : p.Table) : BitRun.Rows :=
  t.map fun e => (f e.2, List.ofFn fun i => f (e.1.val i))

theorem reprRows_spec (f : ℕ → Word) (hf : ∀ n, value (f n) = n) (t : p.Table) :
    Represents p t (reprRows p f t) := by
  simp [Represents,reprRows,List.map_ofFn,Function.comp_def,hf]

theorem writeRows_repr (f : ℕ → Word) (hf : ∀ n, value (f n) = n) (t : p.Table) :
    writeRows (stock p) (reprRows p f t) = emit p t :=
  writeRows_of_rep p (reprRows_spec p f hf t) (word_length ..)

/-- The usual little-endian binary input representation, with one bit for 0. -/
def binary (n : ℕ) := word (n.log2+1) n

theorem binary_value (n : ℕ) : value (binary n) = n :=
  value_word _ _ Nat.lt_log2_self

def writeTable (t : p.Table) := writeRows (stock p) (reprRows p binary t)

theorem writeTable_eq (t : p.Table) : writeTable p t = emit p t :=
  writeRows_repr p binary binary_value t

theorem writeTable_exact (t : p.Table) :
    (writeTable p t).out = (p.encode t).1 ∧
    (writeTable p t).steps = 1 + t.length * (2 + 2*(m+1) + 2*((m+1)*p.fieldBits)) := by
  rw [writeTable_eq]
  exact emit_exact p t

theorem writeTable_spec {t : p.Table} (ho : (p.tableUsage t).IsOptimal p.demand)
    (ht : t.length ≤ bound m) :
    Written p t (writeTable p t).out (writeTable p t).steps := by
  rw [writeTable_eq]
  exact written p ho ht

end CuttingStockProblem.Cells820.Writeback
