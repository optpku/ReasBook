/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueBlocks

/-! A single program for the system at the head of the residual queue.
The original dimension bounds the column count by the typed path.
The right-hand side bounds the row count even for a zero-column child. -/
namespace FlatnessBits.QueueLayout
open LiftPath Binary SystemReader
open QueueBlocks (data)
open BitRoutine (chain second)

def entries (s : Input) := (List.ofFn fun i ↦ s.A i).flatMap List.ofFn
def rhs (s : Input) := List.ofFn s.b

theorem shape (s : Input) :
    (entries s).length = s.m * s.n ∧ (rhs s).length = s.m := by
  have h := SystemFrames.count s
  change (entries s ++ rhs s).length = _ at h
  have hr : (rhs s).length = s.m := List.length_ofFn
  rw [List.length_append, hr] at h
  exact ⟨by omega, hr⟩

theorem enough (qs : List ℚ) : qs.length ≤ (data qs).length := by
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih =>
    unfold data at *
    rw [List.length_cons, List.flatMap_cons, List.length_append, rational_length]
    omega

def fields (s : Input) (tail : Bits) := data (entries s) ++ (data (rhs s) ++ tail)
def output (ys : Bits) (s : Input) (tail : Bits) :=
  QueuePair.header ys s.m s.n ++ QueueBlocks.output (entries s) (rhs s) tail

def split (k : ℕ) := (QueueCount.prepare k).seq QueueBlocks.routine

theorem blocks (s : Input) (k : ℕ) (hn : s.n ≤ k) (tail : Bits) :
    (split k).Emits (natural s.m ++ natural s.n ++ fields s tail)
      (QueueBlocks.output (entries s) (rhs s) tail) := by
  have h := QueueBlocks.emits (entries s) (rhs s) tail
  obtain ⟨ha, hb⟩ := shape s
  rw [QueueBlocks.input, ha, hb] at h
  refine chain (QueueCount.prepared k s.m s.n _ hn ?_) h
  have hv := enough (entries s)
  have hw := enough (rhs s)
  simp only [fields, List.length_append]
  omega

def stage (w k : ℕ) := (QueuePair.routine w).seq (split k).tail.tail

theorem stage_emits (ys : Bits) (s : Input) (k : ℕ) (hn : s.n ≤ k) (tail : Bits) :
    (stage ys.length k).Emits (QueuePair.header ys s.m s.n ++ fields s tail)
      (output ys s tail) := by
  have h := second (QueueHeader.output ys s.m) (second s.n.bits (blocks s k hn tail))
  rw [← FramePair.natural_frame] at h
  refine chain (QueuePair.emits ys _ _ _) ?_
  simpa only [QueuePair.header, output, List.append_assoc] using h

def reader (ticks : Bits) (k : ℕ) :=
  (QueueHeader.routine ticks).seq (stage ticks.length k)

theorem system_read {ticks ys : Bits} {d : ℕ} (hd : QueueDebit.debit ticks = some (ys, d))
    (s : Input) (k : ℕ) (hn : s.n ≤ k) (tail : Bits) :
    (reader ticks k).Emits (s.encode ++ tail) (output ys s tail) := by
  have h := QueueHeader.transfer hd s.m (natural s.n ++ fields s tail)
  have hx : s.encode ++ tail = natural s.m ++ (natural s.n ++ fields s tail) := by
    rw [SystemFrames.encode]
    simp only [fields, SystemFrames.entries, entries, rhs, data, List.flatMap_append, List.append_assoc]
  have he := stage_emits ys s k hn tail
  rw [(BorrowCost.single hd).1] at he
  rw [hx]
  refine chain ⟨_, h⟩ ?_
  simpa only [QueuePair.header, List.append_assoc] using he

def suffixOf {k : ℕ} (r : Residual k) (tail : Bits) :=
  ResidualPath.encode r.path ++ (ResidualFrame.pack r.ellipsoid ++ tail)

theorem record {k : ℕ} {ticks ys : Bits} {d : ℕ} (hd : QueueDebit.debit ticks = some (ys, d))
    (r : Residual k) (tail : Bits) :
    (reader ticks k).Emits (ResidualStorage.record r ++ tail)
      (output ys r.s (suffixOf r tail)) := by
  simpa only [ResidualStorage.record, suffixOf, List.append_assoc] using
    system_read hd r.s k r.path.dimension (suffixOf r tail)

/-- For fixed original dimension the same program and polynomial work on every
nonempty queue. The post-debit clock is carried alongside the row field. -/
theorem certified (k : ℕ) :
    let ticks := (QueueLimit.limit k).bits
    ∃ (p : Polynomial ℕ) (ys : Bits), CounterBits.value ys + 1 = QueueLimit.limit k ∧
      ys.length = ticks.length ∧ ∀ (r : Residual k) (tail : Bits),
        let xs := ResidualStorage.record r ++ tail
        let z := output ys r.s (suffixOf r tail)
        ∃ t, run (reader ticks k).code xs (p.eval xs.length) = some (z, t) ∧
          z.length < t ∧ t ≤ p.eval xs.length := by
  intro ticks
  have hl : ∀ j, 0 < QueueLimit.limit j := by
    intro j
    induction j with
    | zero => exact Nat.zero_lt_one
    | succ n ih =>
      rw [QueueLimit.limit]
      exact Nat.mul_pos (by omega) ih
  obtain ⟨_, hp⟩ := QueueDebit.certified
  obtain ⟨ys, d, hd, hv, hw, _⟩ := hp ticks (by rw [CounterBits.bits]; exact hl k)
  rw [CounterBits.bits] at hv
  obtain ⟨p, he⟩ := (reader ticks k).polynomial
  refine ⟨p, ys, hv.symm, hw, ?_⟩
  intro r tail xs z
  rw [he]
  exact BitRoutine.measured (record hd r tail)

end FlatnessBits.QueueLayout
