/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SignedVectorWriter
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EmitNatural
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SystemReader

/-! Serialize a queue system using finite bit emitters and stack scans
for all joins, including the numerator/denominator boundary. Preparing
the typed arrays, widths and fixed-width inputs remains host work. -/
namespace FlatnessBits.QueueSystem
open Polynomial QueueFields QueueBuild SystemReader

def natWord (d : ℕ) : Output :=
  (EmitNatural.emit (Binary.word d.size d)).get (by
    rw [EmitNatural.execution _ _ le_rfl]
    rfl)

theorem nat_spec (d : ℕ) : Writes (natWord d) (natural d) (5*X) := by
  refine ⟨_,Option.get_of_eq_some _ (EmitNatural.execution d.size d le_rfl),?_⟩
  rw [eval_mul,eval_ofNat,eval_X,natural_length,EmitNatural.cost]
  omega

def entry (q : ℚ) := cat (SignedVectorWriter.put q.num) (natWord q.den)

noncomputable def entryBound := pair SignedOutput.bound (5*X)

theorem entry_spec (q : ℚ) : Writes (entry q) (rational q) entryBound :=
  combine (SignedVectorWriter.signed _) (nat_spec _)

def data (s : Input) := (List.ofFn (fun i ↦ s.A i)).flatMap List.ofFn ++ List.ofFn s.b

def emit (s : Input) : Output :=
  cat (cat (natWord s.m) (natWord s.n)) (QueueBuild.collect entry (data s))

noncomputable def budget := pair (pair (5*X) (5*X)) (limit entryBound)

theorem certified (s : Input) : Writes (emit s) s.encode budget := by
  have h := combine (combine (nat_spec s.m) (nat_spec s.n))
    (writes entry rational entry_spec (by intro q; simp [rational,integer]) (data s))
  simpa only [emit,Input.encode,system,data,List.flatMap_append,List.flatMap_assoc,
    List.append_assoc,rationals,budget] using h

end FlatnessBits.QueueSystem
