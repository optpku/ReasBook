/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FieldsTriple

/- Table operations follow the finite instruction sequence to halt. The
   length bounds used to prove termination are not arguments of the evaluator. -/
namespace FlatnessBits.HaltTable
open Conforti96 RationalOrthogonal WordTableLimit RawCanonical
open FieldsBuild (Tape source input init wrap)
variable {n : ℕ}

def Success {α : Type} (r : Option α) : Prop := ∃ z, r = some z

theorem halts {p : Program} {xs : Bits} {f : ℕ}
    (h : Success (IndexedCode.evalCode p xs f)) : TotalRun.Halts p xs := by
  obtain ⟨⟨ys,t⟩,he⟩ := h
  rw [IndexedCode.exact_run] at he
  exact ⟨_,_,_,he⟩

def execute (p : Program) (xs : Bits) (h : TotalRun.Halts p xs) :=
  some (TotalRun.run p xs h)

theorem agrees {p : Program} {xs : Bits} {f : ℕ}
    (h : Success (IndexedCode.evalCode p xs f)) (g : TotalRun.Halts p xs) :
    execute p xs g = IndexedCode.evalCode p xs f := by
  obtain ⟨⟨ys,t⟩,he⟩ := h
  rw [IndexedCode.exact_run] at he ⊢
  rw [execute,TotalRun.agrees g he,he]

theorem one (j : Fin n) (xs : Tape n) : Success (TableSlice.extract j xs.val) := by
  obtain ⟨_,_,_,e⟩ := FieldsBuild.readable j xs
  exact ⟨_,e⟩

def select (j : Fin n) (xs : Tape n) :=
  execute (TableSlice.read j) xs.val (halts (one j xs))

theorem select_eq (j : Fin n) (xs : Tape n) : select j xs = TableSlice.extract j xs.val :=
  agrees (one j xs) _

def fetch (j : Fin n) (xs : Tape n) : Option (Vec n × ℕ) :=
  let y := FieldsPair.consume n (select j xs) (by rw [select_eq]; exact FieldsBuild.readable j xs)
  some (y.1,y.2.2)

theorem fetch_eq : @fetch n = @FieldsBuild.fetch n := by
  funext j xs
  simp only [fetch,FieldsBuild.fetch,select_eq]

def joined (v : Vec n) (ys : Tape n) : Bits × ℕ :=
  let a := WireWriter.collect WireWriter.entry (List.ofFn v)
  WireJoin.left a.1 ys.val [] a.2

theorem update_ok (j : Fin n) (v : Vec n) (ys : Tape n) :
    Success (IndexedCode.evalCode (TableSlice.replace j) (joined v ys).1
      (1+n*(5*(joined v ys).1.length+1))) := by
  obtain ⟨xs,T,rfl⟩ := ys
  obtain ⟨t,h,_⟩ := TableWire.store_spec j v T
  unfold TableWire.store at h
  obtain ⟨z,hz,_⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨z,hz⟩

def store (j : Fin n) (v : Vec n) (ys : Tape n) : Option (Bits × ℕ) :=
  let z := joined v ys
  let a := TotalRun.run (TableSlice.replace j) z.1 (halts (update_ok j v ys))
  some (a.1,z.2+a.2)

theorem store_eq (j : Fin n) (v : Vec n) (ys : Tape n) :
    store j v ys = TableWire.store j v ys.val := by
  have e := agrees (update_ok j v ys) (halts (update_ok j v ys))
  change _ = (do
    let (zs,u) ← IndexedCode.evalCode (TableSlice.replace j) (joined v ys).1
      (1+n*(5*(joined v ys).1.length+1))
    return (zs,(joined v ys).2+u))
  rw [← e]
  rfl

def scan (x : Vec n) (ys : Tape n) : List (Fin n) → Vec n → Option (Vec n × ℕ)
  | [], r => some (r,0)
  | i::is, r => do
    let (y,a) ← fetch i ys
    let (q,t) ← WordOrthogonalRatio.run x y
    let (s,u) ← WordOrthogonalStep.run r y q
    let (v,w) ← scan x ys is s
    return (v,a+t+u+w)


theorem scan_eq : @scan n = @FieldsBuild.scan n := by
  funext x ys l
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext r
    simp only [scan,FieldsBuild.scan,fetch_eq,ih]

def next (j : Fin n) (xs ys : Tape n) : Option (Bits × ℕ) := do
  let (x,a) ← fetch j xs
  let (v,t) ← scan x ys ((Finset.Iio j).sort (· ≤ ·)) x
  let (zs,u) ← store j v ys
  return (zs,a+t+u)


theorem next_eq : @HaltTable.next n = @FieldsBuild.next n := by
  funext j xs ys
  simp only [HaltTable.next,FieldsBuild.next,fetch_eq,scan_eq,store_eq]

def step (j : Fin n) (xs ys : Tape n) := wrap n (next j xs ys) (by
  rw [next_eq]
  exact FieldsBuild.stepped j xs ys)

theorem step_eq : @step n = @FieldsBuild.step n := by
  funext j xs ys
  simp only [step,FieldsBuild.step,next_eq]

def build (xs : Tape n) : ℕ → Tape n × ℕ
  | 0 => init n
  | m+1 =>
    let z := build xs m
    if h : m < n then
      let w := step ⟨m,h⟩ xs z.1
      (w.1,z.2+w.2)
    else z


theorem build_eq : @build n = @FieldsBuild.build n := by
  funext xs m
  induction m with
  | zero => rfl
  | succ m ih => simp only [build,FieldsBuild.build,ih,step_eq]

def prepare (B : RationalBasis n) (U : Change n) (cap : ℕ) : Option (Bits × ℕ) :=
  let a := input B U cap
  let b := build a.1 n
  some (WireJoin.left a.1.val b.1.val [] (a.2+b.2))


theorem prepare_eq : @prepare n = @FieldsBuild.prepare n := by
  funext B U c
  simp only [prepare,FieldsBuild.prepare,build_eq]

end FlatnessBits.HaltTable
