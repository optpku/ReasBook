/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerOperand

namespace FlatnessBits.LayerPort
open LiftPath BranchTape LayerCells Binary
open ResidualStorage (record)
variable {k : ℕ} {r : Residual k} {rs : Queue k} {raw bs : Bits}

/-- Single segment after the local call. A continuing queue carries true,
a terminal point carries its original false tag. -/
def machine (k : ℕ) :=
  (BitRoutine.head true (LayerLiftCode.liftResult k)).seq
    (LayerSwitch.dispatch k (FieldBranch.tag true MatrixCommit.copyBits))

def input (raw suffixBits : Bits) :=
  let w := QueueFields.framed raw
  let x := RoutineRun.attach w.1 suffixBits
  (x.1, w.2 + x.2)

theorem joined (raw tail : Bits) :
    input raw tail = (frame raw ++ tail, 5*raw.length + 2*tail.length + 6) := by
  simp only [input, QueueFields.framed_spec, RoutineRun.attached, SystemFrames.frame_length,
    Prod.mk.injEq, true_and]
  omega

def send (k : ℕ) (raw tail : Bits) := do
  let x := input raw tail
  let (y, u) ← IndexedCode.compute (machine k) x.1
  return (y, x.2 + u)

def Valid (k : ℕ) (xs : Bits) :=
  ∀ x tail t, Cursor.payload xs = some (x,tail,t) → LayerOperand.Valid k x

def relay (k : ℕ) (xs : Bits) (h : Valid k xs)
    (get : ∀ x, LayerOperand.Valid k x → Option (Bits × ℕ))
    (put : Bits → Bits → Option (Bits × ℕ)) : Option (Bits × ℕ) :=
  match he : Cursor.payload xs with
  | none => none
  | some (x,tail,t) => do
    let (y,u) ← get x (h x tail t he)
    let (z,v) ← put y tail
    return (z,t+u+v)

def visit (k : ℕ) (xs : Bits) (h : Valid k xs) :=
  relay k xs h (LayerOperand.read k) (send k)

theorem legal (rs : Queue k) (hr : MarkerResidual.Active r) : Valid k (pack (r :: rs)) := by
  intro x tail t h
  rw [LayerCells.cons, Cursor.same, QueueUnpack.raw] at h
  cases h
  exact LayerOperand.legal hr

def Delivered (k : ℕ) (raw tail out : Bits) :=
  (machine k).Emits (frame raw ++ tail) out

theorem deliver {tail w : Bits}
    (ha : (LayerLiftCode.liftResult k).Emits raw w)
    (hb : (LayerSwitch.dispatch k (FieldBranch.tag true MatrixCommit.copyBits)).Emits
      (frame w ++ tail) bs) : Delivered k raw tail bs := by
  unfold Delivered machine
  apply BitRoutine.chain (BitRoutine.first true tail ha)
  exact hb

theorem point (z : Fin r.s.n → ℤ) (tail : Bits) :
    Delivered k (false :: LayerLiftCode.request r.path z) tail
      (TapeReplay.encode (some (r.path.apply z))) :=
  deliver (LayerLiftCode.point r.path z)
    (LayerSwitch.point _ _ _ _)

theorem leaf {vs : Queue k} {c : ℕ} (tail : Bits) (hs : LayerReadout.Scan vs bs c) :
    Delivered k (true :: pack vs) tail bs :=
  deliver (LayerLiftCode.split k (pack vs))
    (LayerSwitch.leaf _ _ (LayerProbe.hit hs))

theorem more {vs : Queue k} {c : ℕ} (rs : Queue k)
    (hm : LayerOutgoing.Miss k (ResidualStorage.encode vs) c) :
    Delivered k (true :: pack vs) (pack rs) (true :: pack (vs ++ rs)) := by
  rw [show pack (vs ++ rs) = pack vs ++ pack rs by simp [pack]]
  exact deliver (LayerLiftCode.split k (pack vs))
    (LayerSwitch.next (LayerProbe.miss (rs := vs) hm)
      (FieldBranch.tagged true (MatrixCommit.copy_spec _)))

theorem sent {tail : Bits} (hd : Delivered k raw tail bs) :
    ∃ t, send k raw tail = some (bs,t) := by
  unfold Delivered at hd
  obtain ⟨v,hv,_,_⟩ := IndexedCode.measured hd
  refine ⟨5*raw.length + 2*tail.length + 6 + v, ?_⟩
  simp only [send,joined,hv,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

set_option maxHeartbeats 40000 in
theorem evaluated (get : ∀ x, LayerOperand.Valid k x → Option (Bits × ℕ))
    (put : Bits → Bits → Option (Bits × ℕ)) {xs x tail : Bits} {t u v : ℕ}
    (h : Valid k xs) (he : Cursor.payload xs = some (x,tail,t))
    (hu : get x (h x tail t he) = some (raw,u))
    (hv : put raw tail = some (bs,v)) :
    relay k xs h get put = some (bs,t+u+v) := by
  rw [relay]
  split <;> rename_i e <;> rw [he] at e <;> cases e
  rw [hu]
  simp only [Option.bind_eq_bind,Option.bind_some,hv,Option.pure_def]

theorem served (hr : MarkerResidual.Active r) (hp : LayerTask.Reply r raw)
    (hd : Delivered k raw (pack rs) bs) :
    ∃ t, visit k (pack (r :: rs)) (legal rs hr) = some (bs,t) := by
  obtain ⟨u,hu⟩ := LayerOperand.read_record hr hp
  obtain ⟨v,hv⟩ := sent hd
  have he : Cursor.payload (pack (r :: rs)) =
      some (record r,pack rs,3 * (record r).length + 2) := by
    rw [LayerCells.cons,Cursor.same,QueueUnpack.raw]
  exact ⟨_, evaluated (LayerOperand.read k) (send k) (legal rs hr) he hu hv⟩

end FlatnessBits.LayerPort
