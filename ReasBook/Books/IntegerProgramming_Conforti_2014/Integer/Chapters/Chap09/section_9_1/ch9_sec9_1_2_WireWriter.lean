/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WireJoin
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueWitness

/-! Serialization of residual systems, paths and witnesses. The writers for
individual numbers stop by following the instructions to halt. Joins consume
the words directly. Extraction of typed entries and conversion to fixed-width
words remain external to the instruction subtotal. -/
namespace FlatnessBits.WireWriter
open QueueFields
variable {k n : ℕ}

def naturalWord (d : ℕ) : Output :=
  TotalRun.run EmitNatural.code (Binary.word d.size d) (by
    exact ⟨_, _, _, EmitNatural.execution d.size d le_rfl⟩)

theorem natural_eq : naturalWord = QueueSystem.natWord := by
  funext d
  rw [naturalWord, TotalRun.agrees _ (EmitNatural.execution d.size d le_rfl),
    QueueSystem.natWord, Option.get_of_eq_some _ (EmitNatural.execution d.size d le_rfl)]

def signed (z : ℤ) : Output :=
  let w := EncodingSize.integer z
  TotalRun.run SignedOutput.code (Binary.word w z) (by
    obtain ⟨t, ht⟩ := SignedOutput.execution w z le_rfl
    exact ⟨_, _, t, ht⟩)

theorem signed_eq : signed = SignedVectorWriter.put := by
  funext z
  obtain ⟨t, ht⟩ := SignedOutput.execution (EncodingSize.integer z) z le_rfl
  simp only [signed, SignedVectorWriter.put, TotalRun.agrees _ ht, Option.get_of_eq_some _ ht]

def join (a b : Output) : Output := WireJoin.left a.1 b.1 [] (a.2 + b.2)

theorem join_eq : join = QueueFields.cat := by
  funext a b
  obtain ⟨xs, t⟩ := a
  obtain ⟨ys, u⟩ := b
  simp only [join, WireJoin.result, cat_spec, List.reverse_nil, List.nil_append, Nat.add_assoc]

def collect {α : Type} (f : α → Output) : List α → Output
  | [] => RoutineRun.attach [] []
  | a :: rest => join (f a) (collect f rest)

theorem collect_eq {α : Type} (f : α → Output) : collect f = QueueBuild.collect f := by
  funext l
  induction l with
  | nil => rfl
  | cons a l ih => rw [collect, join_eq, ih, QueueBuild.collect]

def entry (q : ℚ) := join (signed q.num) (naturalWord q.den)

theorem entry_eq : entry = QueueSystem.entry := by
  funext q
  rw [entry, join_eq, signed_eq, natural_eq, QueueSystem.entry]

def systemWord (s : SystemReader.Input) : Output :=
  join (join (naturalWord s.m) (naturalWord s.n)) (collect entry (QueueSystem.data s))

theorem system_eq : systemWord = QueueSystem.emit := by
  funext s
  rw [systemWord, join_eq, natural_eq, entry_eq, collect_eq, QueueSystem.emit]

def path (p : LiftPath.Path k n) := collect signed (QueuePathWriter.fields p)

theorem path_eq : path (k := k) (n := n) = QueuePathWriter.emit := by
  funext p
  rw [path, signed_eq, collect_eq, QueuePathWriter.emit]

def ellipsoid (e : Option Bits) : Output :=
  let (xs, t) := WireJoin.enclose (e.getD []) [] 0
  let (ys, u) := RoutineRun.attach [e.isSome] xs
  (ys, t + u)

theorem ellipsoid_eq : ellipsoid = QueueFields.field := by
  funext e
  simp only [ellipsoid, QueueFields.field, WireJoin.enclose_eq, framed_spec, Nat.zero_add,
    List.reverse_nil, List.nil_append]

def item (r : LiftPath.Residual k) : Output :=
  join (join (systemWord r.s) (path r.path)) (ellipsoid r.ellipsoid)

theorem item_eq : item (k := k) = QueueOutput.item := by
  funext r
  rw [item, join_eq, system_eq, path_eq, ellipsoid_eq]
  rfl

def store (ts : BranchTape.Queue k) (suffix : Bits) : Output :=
  let (xs, t) := collect item ts
  let (ys, u) := WireJoin.push xs suffix
  (ys, t + u)

theorem store_eq : store (k := k) = QueueOutput.store := by
  funext ts suffix
  rw [store, collect_eq, item_eq, ← WireJoin.store_eq, WireJoin.store]
  rfl

def witness : TapeEnd.Answer n → Output
  | none => RoutineRun.attach [true] []
  | some z =>
    if n = 0 then RoutineRun.attach [false] []
    else
      let (xs, t) := collect signed (List.ofFn z)
      let (ys, u) := RoutineRun.attach [false] xs
      (ys, t + u)

theorem witness_eq : witness (n := n) = QueueWitness.emit := by
  funext a
  cases a with
  | none => rfl
  | some z => rw [witness, collect_eq, signed_eq, QueueWitness.emit, SignedVectorWriter.tagged]

end FlatnessBits.WireWriter
