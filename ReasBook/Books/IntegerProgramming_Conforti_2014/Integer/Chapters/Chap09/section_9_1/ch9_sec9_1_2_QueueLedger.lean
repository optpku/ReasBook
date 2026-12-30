/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BorrowCost
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ResidualSearch

/-! Partition the observed search cost at every visit. Count the debit
even on the final hit, but charge the empty test only on exhaustion. -/
namespace FlatnessBits.QueueLedger
open BranchTape LiftPath ResidualStorage
open BorrowCost (ones spend)
variable {k : ℕ}

structure Visit where
  clock : ℕ
  input : ℕ
  solve : ℕ
  write : ℕ

def work (v : Visit) := v.input + v.solve + v.write
def finish (a : TapeEnd.Answer k) := if a.isSome then 0 else 3

inductive History {k : ℕ} :
    Bits → Queue k → TapeEnd.Answer k → ℕ → List Visit → Bits → Prop
  | empty (ticks : Bits) : History ticks ([] : Queue k) none 3 [] ticks
  | found {ticks ys : Bits} {r : Residual k} {rs : Queue k} {z : Fin k → ℤ} {d i t : ℕ}
      (clock : QueueDebit.debit ticks = some (ys, d))
      (input : QueueInput.parse k (encode (r :: rs)) = some (r, encode rs, i))
      (solve : ResidualAnswer.visit r = some (.found z, t)) :
      History ticks (r :: rs) (some z) (4 + d + i + t) [⟨d, i, t, 0⟩] ys
  | step {ticks ys rem : Bits} {r : Residual k} {rs ts : Queue k}
      {a : TapeEnd.Answer k} {d i t u : ℕ} {vs : List Visit}
      (clock : QueueDebit.debit ticks = some (ys, d))
      (input : QueueInput.parse k (encode (r :: rs)) = some (r, encode rs, i))
      (solve : ResidualAnswer.visit r = some (.next ts, t))
      (rest : History ys (ts ++ rs) a u vs rem) :
      History ticks (r :: rs) a (4 + d + i + t + QueueOutput.debit ts rs + u)
        (⟨d, i, t, QueueOutput.debit ts rs⟩ :: vs) rem

variable {ticks rem : Bits} {rs : Queue k} {a : TapeEnd.Answer k} {u : ℕ} {vs : List Visit}

theorem execution (h : History ticks rs a u vs rem) :
    QueueGuard.loop k ticks (encode rs) = some (a, u) := by
  induction h with
  | empty => exact QueueGuard.nil _ _
  | @found ticks ys r rs z d i t hd hi hv =>
    rw [QueueGuard.visit _ _ (encode (r :: rs)) (nonempty r (encode rs)), hd, hi]
    simp only [Option.bind_eq_bind, Option.bind_some, hv, Option.pure_def]
  | @step ticks ys rem r rs ts a d i t u vs hd hi hv _ ih =>
    rw [QueueGuard.visit _ _ (encode (r :: rs)) (nonempty r (encode rs)), hd, hi]
    simp only [Option.bind_eq_bind, Option.bind_some, hv, QueueOutput.stored, ih,
      Option.pure_def]

theorem trace (h : QueueGuard.loop k ticks (encode rs) = some (a, u)) :
    ∃ vs rem, History ticks rs a u vs rem := by
  induction hj : CounterBits.value ticks using Nat.strong_induction_on
      generalizing ticks rs u a with
  | h m ih =>
    cases rs with
    | nil =>
      change QueueGuard.loop k ticks [] = _ at h
      rw [QueueGuard.nil] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨[], ticks, .empty ticks⟩
    | cons r rs =>
      rw [QueueGuard.visit _ _ (encode (r :: rs)) (nonempty r (encode rs))] at h
      obtain ⟨i, hi, _⟩ := QueueInput.head r rs
      obtain ⟨⟨ys, d⟩, hd, hx⟩ := Option.bind_eq_some_iff.mp h
      simp only [hi, Option.bind_eq_bind, Option.bind_some] at hx
      obtain ⟨⟨y, t⟩, hv, he⟩ := Option.bind_eq_some_iff.mp hx
      cases y with
      | found z =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
        exact ⟨_, _, .found hd hi hv⟩
      | next ts =>
        simp only [QueueOutput.stored] at he
        obtain ⟨⟨b, w⟩, hw, hb⟩ := Option.bind_eq_some_iff.mp he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        have lt := QueueDebit.decreases hd
        rw [hj] at lt
        obtain ⟨vs, rem, hs⟩ := ih _ lt hw rfl
        exact ⟨_, _, .step hd hi hv hs⟩

theorem charges (h : History ticks rs a u vs rem) :
    spend vs.length ticks = some (rem, (vs.map Visit.clock).sum) ∧
      u = (vs.map work).sum + (vs.map Visit.clock).sum + 4 * vs.length + finish a := by
  induction h with
  | empty => exact ⟨rfl, rfl⟩
  | found hd _ _ =>
    constructor
    · rw [List.length_singleton, spend, hd]
      rfl
    · simp [work, finish]
      omega
  | step hd _ _ _ ih =>
    constructor
    · rw [List.length_cons, spend, hd]
      simp only [Option.bind_eq_bind, Option.bind_some, ih.1, List.map_cons, List.sum_cons,
        Option.pure_def]
    · simp only [List.map_cons, List.sum_cons, work, List.length_cons]
      omega

theorem debit (h : History ticks rs a u vs rem) :
    CounterBits.value ticks = CounterBits.value rem + vs.length ∧
      rem.length = ticks.length ∧
      u + 2 * ones ticks = (vs.map work).sum + vs.length * (2 * ticks.length + 9) +
        2 * ones rem + finish a := by
  obtain ⟨hs, he⟩ := charges h
  have hn : vs.length ≤ CounterBits.value ticks := by
    by_contra! hh
    rw [(BorrowCost.exhausted _ _).mpr hh] at hs
    cases hs
  obtain ⟨ys, d, hd, hv, hl, hw, _⟩ := BorrowCost.total _ _ hn
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hd.symm.trans hs))
  refine ⟨hv, hl, ?_⟩
  rw [Nat.mul_add] at hw
  rw [Nat.mul_add]
  omega

/-- An exact account from the first serialization through the final visit.
The count excludes the host steps of constructing and decoding fields. -/
theorem pending (r : Residual k) (j : ℕ)
    (h : ResidualSearch.resume j (.pending r) = some (a, u)) :
    let start := (QueueLimit.limit j).bits
    ∃ vs rem t, History start [r] a t vs rem ∧
      QueueLimit.limit j = CounterBits.value rem + vs.length ∧
      rem.length = start.length ∧
      u + 2 * ones start =
        QueueOutput.debit [r] [] + start.length + (vs.map work).sum +
        vs.length * (2 * start.length + 9) + 2 * ones rem + finish a := by
  intro start
  have he := QueueOutput.stored [r] []
  rw [List.append_nil] at he
  change QueueOutput.store [r] [] = _ at he
  rw [ResidualSearch.resume, he] at h
  simp only [QueueBoot.exact, QueueBoot.pay, Option.bind_eq_bind] at h
  cases hu : QueueGuard.loop k start (encode [r]) with
  | none =>
    unfold start at hu
    simp [hu] at h
  | some v =>
    obtain ⟨b, t⟩ := v
    obtain ⟨vs, rem, hv⟩ := trace hu
    obtain ⟨hl, hw, hc⟩ := debit hv
    unfold start at hu hl
    rw [CounterBits.bits] at hl
    simp only [hu, Option.map_some, Option.bind_some, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨vs, rem, t, hv, hl, hw, ?_⟩
    unfold start at *
    omega

end FlatnessBits.QueueLedger
