/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerEngine

namespace FlatnessBits.LayerBoot
open BranchTape LiftPath LayerCells LayerTask LayerGateView LayerAssemble
variable {k : ℕ} {a : Answer k} {bs x : Bits} {t : ℕ}

def write : Answer k → Bits × ℕ
  | none => RoutineRun.attach [] []
  | some r => QueueFields.framed (ResidualStorage.record r)

theorem written (a : Answer k) : (write a).1 = pack a.toList := by
  cases a with
  | none => rw [write,RoutineRun.attached]; rfl
  | some r => rw [write,QueueFields.framed_spec]; simp [pack]

def probe (a : Answer k) := do
  let w := write a
  let (y,u) ← IndexedCode.compute (LayerProbe.machine k) w.1
  return (y,w.2+u)

theorem emitted (a : Answer k) (h : (LayerProbe.machine k).Emits (pack a.toList) x) :
    ∃ t, probe a = some (x,t) := by
  obtain ⟨u,hu,_,_⟩ := IndexedCode.measured h
  refine ⟨(write a).2 + u, ?_⟩
  simp only [probe,written,hu,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

def Known (a : Answer k) := ∃ y, Start a y

theorem safeSeed (h : Known a) (he : probe a = some (x,t)) : Allowed k x := by
  obtain ⟨bs,hh⟩ := h
  rcases hh with ⟨_,hs⟩ | ⟨_,_,hm,_,ht⟩
  · obtain ⟨_,hw⟩ := emitted a (LayerProbe.hit hs)
    rw [he] at hw
    cases hw
    exact done _
  · obtain ⟨_,hw⟩ := emitted a (LayerProbe.miss (rs := a.toList) hm)
    rw [he] at hw
    cases hw
    exact queued ht

def resume (k : ℕ) (x : Bits) (h : Allowed k x) : Option (Bits × ℕ) := do
  let (b,ys,t) ← TagReader.tag x
  if b then
    let (z,u) ← LayerEngine.loop k (LayerLimit.allowance k + 2) x h
    return (z,t+u)
  else
    let z := RoutineRun.attach [] ys
    return (z.1,t+z.2)

def run (a : Answer k) (h : Known a) : Option (Bits × ℕ) :=
  match he : probe a with
  | none => none
  | some (x,t) => (resume k x (safeSeed h he)).map fun w ↦ (w.1,t+w.2)

theorem restored (h : Known a) (he : probe a = some (x,t)) :
    run a h = (resume k x (safeSeed h he)).map fun w ↦ (w.1,t+w.2) := by
  rw [run]
  split <;> rename_i g <;> rw [he] at g <;> cases g
  rfl

theorem complete (h : Known a) (hs : Start a bs) : ∃ u, run a h = some (bs,u) := by
  rcases hs with ⟨_,hc⟩ | ⟨_,_,hm,hi,ht⟩
  · obtain ⟨t,he⟩ := emitted a (LayerProbe.hit hc)
    rw [restored h he]
    simp [resume,TagReader.tag_cons,RoutineRun.attached]
  · obtain ⟨t,he⟩ := emitted a (LayerProbe.miss (rs := a.toList) hm)
    obtain ⟨u,hu⟩ := LayerEngine.runRoute ht _ hi
    rw [restored h he]
    simp [resume,TagReader.tag_cons,hu]

end FlatnessBits.LayerBoot
