/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LiveInvariant
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WireWriter

/-! Recur on the words returned by the queue machines. The natural value of
the clock is used only in the termination proof. No initial fold or shadow
fuel parameter is evaluated in the loop. -/
namespace FlatnessBits.LiveQueue
open BranchTape ResidualStorage
variable {k : ℕ} {ticks xs : Bits}

structure Driver (k : ℕ) where
  step : Bits → Bits → Option (QueueDispatch.Event k × ℕ)
  store : Queue k → Bits → Bits × ℕ
  inv : Bits → Bits → Prop
  next : ∀ {w x y rs z t}, inv w x → step w x = some (.next y rs z, t) →
    inv y (store rs z).1 ∧ CounterBits.value w = CounterBits.value y + 1

def drive (d : Driver k) (w x : Bits) (h : d.inv w x) : Option (TapeEnd.Answer k × ℕ) :=
  match hs : d.step w x with
  | none => none
  | some (.stop, g) => some (none, g)
  | some (.found z, g) => some (some z, g)
  | some (.next y rs z, g) => do
    let out := d.store rs z
    let (a, u) ← drive d y out.1 (d.next h hs).1
    return (a, g + out.2 + u)
termination_by CounterBits.value w
decreasing_by
  exact Nat.lt_of_succ_le (d.next h hs).2.ge

def machine (k : ℕ) : Driver k where
  step := StreamEntry.step k
  store := WireWriter.store
  inv := Ready k
  next := by
    intro w x y rs z t h hs
    rw [WireWriter.store_eq]
    exact advance h hs

def process (k : ℕ) (w x : Bits) (h : Ready k w x) := drive (machine k) w x h

private theorem unfold_drive (d : Driver k) (w x : Bits) (h : d.inv w x)
    (f : Bits → Bits → Option (TapeEnd.Answer k × ℕ))
    (ih : ∀ {v z}, (hv : d.inv v z) → CounterBits.value w = CounterBits.value v + 1 →
      drive d v z hv = f v z) :
    drive d w x h = (do
      let (e, g) ← d.step w x
      match e with
      | .stop => return (none, g)
      | .found b => return (some b, g)
      | .next y rs z =>
        let (zs, t) := d.store rs z
        let (a, u) ← f y zs
        return (a, g + t + u)) := by
  rw [drive]
  split <;> rename_i he <;> (conv_rhs => rw [he])
  · rfl
  · rfl
  · rfl
  · obtain ⟨hv, hd⟩ := d.next h he
    simp only [ih hv hd]
    rfl

theorem agrees (h : Ready k ticks xs) :
    process k ticks xs h = StreamQueue.process k ticks xs := by
  unfold process StreamQueue.process
  induction hj : CounterBits.value ticks generalizing ticks xs with
  | zero =>
    have he := zero h hj
    subst xs
    obtain ⟨_, _, ht⟩ := StreamEntry.terminal k ticks
    have hm := unfold_drive (machine k) ticks [] h (StreamQueue.loop k 0)
      (by intro v z hv hd; omega)
    rw [hm, StreamQueue.loop]
    simp only [machine, ht, Option.bind_eq_bind, Option.bind_some]
  | succ j ih =>
    have hm := unfold_drive (machine k) ticks xs h (StreamQueue.loop k j)
      (by
        intro v z hv hd
        exact ih hv (by omega))
    rw [hm, StreamQueue.loop]
    simp only [machine, WireWriter.store_eq]
    rfl

end FlatnessBits.LiveQueue
