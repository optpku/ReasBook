/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_HaltTable

namespace FlatnessBits.HaltProject
open Conforti96 RationalOrthogonal RationalAdjacent WordTableLimit RawCanonical
open HaltTable (agrees halts Success)
variable {n : ℕ} (B : RationalBasis n) (U : Change n)

def tables (cap : ℕ) :=
  (HaltTable.prepare B U cap).get (by
    rw [HaltTable.prepare_eq]
    obtain ⟨_,h⟩ := FieldsBuild.prepared
    obtain ⟨_,e,_⟩ := h B U cap
    rw [e]; rfl)

theorem ordered (cap : ℕ) :
    FieldsBuild.prepare B U cap = some (tables B U cap) := by
  rw [← HaltTable.prepare_eq]
  exact (Option.some_get _).symm

theorem valid (cap : ℕ) : FieldsTriple.Tables n (tables B U cap).1 := by
  obtain ⟨_,h⟩ := FieldsBuild.prepared
  obtain ⟨t,e,_⟩ := h B U cap
  rw [ordered] at e
  exact ⟨_,_,(Prod.mk.inj (Option.some.inj e)).1⟩

theorem two (j k : Fin n) (xs : Bits) (h : FieldsTriple.Tables n xs) :
    Success (IndexedCode.evalCode (TableSlice.pair j k) xs (10*xs.length+3)) := by
  obtain ⟨A,T,rfl⟩ := h
  obtain ⟨t,e,_⟩ := TableSlice.pair_spec A T j k []
  rw [List.append_nil] at e
  rw [IndexedCode.exact_run]
  exact ⟨_,e⟩

def retrieve (j k : Fin n) (cap : ℕ) : Option (Bits × ℕ) := do
  let z := tables B U cap
  let (ys,u) ← HaltTable.execute (TableSlice.pair j k) z.1 (halts (two j k _ (valid B U cap)))
  return (ys,z.2+u)

theorem retrieve_eq : @retrieve n = @FieldsPair.retrieve n := by
  funext A V i j c
  rw [FieldsPair.retrieve,ordered]
  simp only [retrieve,agrees (two i j _ (valid A V c)),Option.bind_eq_bind,Option.bind_some]

def coefficient (j k : Fin n) (cap : ℕ) :=
  FieldsPair.finish n (retrieve B U j k cap) (by
    rw [retrieve_eq]
    exact FieldsPair.ready B U j k cap)

theorem coefficient_eq : @coefficient n = @FieldsPair.coefficient n := by
  funext A V i j c
  simp only [coefficient,FieldsPair.coefficient,retrieve_eq]

theorem three (i : Fin (n-1)) (xs : Bits) (h : FieldsTriple.Tables n xs) :
    Success (FieldsTriple.retrieve3 (n:=n) i xs) := by
  obtain ⟨_,_,_,_,e⟩ := FieldsTriple.good (n:=n) i xs h
  exact ⟨_,e⟩

def triple (i : Fin (n-1)) (xs : Bits) (h : FieldsTriple.Tables n xs) :=
  HaltTable.execute (FlagWire.triple (right n i) (left n i)) xs (halts (three (n:=n) i xs h))

theorem triple_eq (i : Fin (n-1)) (xs : Bits) (h : FieldsTriple.Tables n xs) :
    triple (n:=n) i xs h = FieldsTriple.retrieve3 (n:=n) i xs :=
  agrees (three (n:=n) i xs h) _

def inspect (i : Fin (n-1)) (xs : Bits) (h : FieldsTriple.Tables n xs) :=
  FieldsTriple.checkRows n (triple (n:=n) i xs h) (by
    rw [triple_eq]
    exact FieldsTriple.good (n:=n) i xs h)

theorem inspect_eq : @inspect n = @FieldsTriple.inspect n := by
  funext i xs h
  simp only [inspect,FieldsTriple.inspect,triple_eq]

def tape (n : ℕ) (xs : Bits) (g : FieldsTriple.Tables n xs) (endWord : Bits × ℕ) :
    List (Fin (n-1)) → Option (Bits × ℕ)
  | [] => some endWord
  | i::is => do
    let (b,t) ← inspect (n:=n) i xs g
    let rest ← tape n xs g endWord is
    return WireWriter.join ([b],t) rest

theorem tape_eq : tape = FieldsTriple.tape := by
  funext d xs h w l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [tape,FieldsTriple.tape,inspect_eq,ih]

open PrintedRun MatrixWrite

def prepare : Option (Bits × ℕ) := do
  let a := tables B U ColumnWire.trialLimit
  let (ys,u) ← tape n a.1 (valid B U _) (emit U) (List.finRange (n-1))
  return (ys,a.2+u)

theorem prepare_eq : @prepare n = @FieldsTriple.prepare n := by
  funext A V
  simp only [prepare,FieldsTriple.prepare,tape_eq,FieldsTriple.preparedInput,tables,HaltTable.prepare_eq]

def flags := (prepare B U).get (by rw [prepare_eq,FieldsTriple.prepared];rfl)

theorem flags_eq : flags B U = (FlagExchange.source B U, FieldsTriple.before B U) :=
  Option.get_of_eq_some _ (by rw [prepare_eq,FieldsTriple.prepared])

theorem fixed : Success (IndexedCode.compute (FlagExchange.machine n) (flags B U).1) := by
  rw [flags_eq]
  exact ⟨_,FlagExchange.execution B U⟩

def run : Option (Bits × Bool × ℕ) := do
  let z := flags B U
  let (b::ys,u) ← HaltTable.execute (FlagExchange.machine n).code z.1 (halts (fixed B U)) | none
  return (ys,b,z.2+u)

theorem run_eq : @run n = @FieldsTriple.run n := by
  funext A V
  have e := agrees (fixed A V) (halts (fixed A V))
  simp only [run,e]
  simp only [flags_eq,FieldsTriple.run,FieldsTriple.prepared,Option.bind_eq_bind,
    Option.bind_some,IndexedCode.compute]
  have hx := FlagExchange.execution A V
  rw [IndexedCode.compute] at hx
  simp only [hx,Option.bind_some]
  cases FlagExchange.output V (RationalAdjacent.pick A V) <;> rfl

end FlatnessBits.HaltProject
