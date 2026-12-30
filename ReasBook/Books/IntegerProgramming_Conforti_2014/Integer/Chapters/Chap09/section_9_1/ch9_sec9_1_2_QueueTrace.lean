/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueTransfer
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueGuard

/-! Check both the successful and continuing branches on the real loop.
The suffix need not even parse. The continuation is the only point at
which the next records can affect the answer, apart from copy time. -/
namespace FlatnessBits.QueueTrace
open LiftPath BranchTape ResidualStorage
variable {k : ℕ}

theorem next_record (r : Residual k) :
    ∃ i, i ≤ QueueInput.bound.eval (record r).length ∧
    ∀ ticks tail, QueueGuard.loop k ticks (record r ++ tail) = (do
      let (ys,d) ← QueueDebit.debit ticks
      let (y,t) ← ResidualAnswer.visit r
      match y with
      | .found z => return (some z,4+d+i+t)
      | .next ts =>
        let (a,u) ← QueueGuard.loop k ys (encode ts ++ tail)
        return (a,4+d+i+t+QueueOutput.debit ts []+4*tail.length+u)) := by
  obtain ⟨i,hi,hr⟩ := QueueTransfer.read r
  refine ⟨i,hi,?_⟩
  intro ticks tail
  rw [QueueGuard.visit _ _ _ (nonempty r tail)]
  cases hd : QueueDebit.debit ticks with
  | none => simp
  | some p =>
    obtain ⟨ys,d⟩ := p
    simp only [Option.bind_eq_bind,Option.bind_some,hr]
    cases hv : ResidualAnswer.visit r with
    | none => simp
    | some a =>
      obtain ⟨a,t⟩ := a
      cases a with
      | found z => rfl
      | next ts =>
        simp only [Option.bind_some,QueueTransfer.write,Nat.add_assoc]

theorem hit (r : Residual k) (ticks ys : Bits) (d t : ℕ) (z : Fin k → ℤ)
    (hd : QueueDebit.debit ticks = some (ys, d))
    (hv : ResidualAnswer.visit r = some (.found z, t)) :
    ∃ cost, cost ≤ 4 + d + QueueInput.bound.eval (record r).length + t ∧
      ∀ tail, QueueGuard.loop k ticks (record r ++ tail) = some (some z,cost) := by
  obtain ⟨i,hi,h⟩ := next_record r
  refine ⟨4+d+i+t,Nat.add_le_add_left hi (4+d) |> fun a ↦ Nat.add_le_add_right a t,?_⟩
  intro tail
  rw [h,hd,hv]
  rfl

/-- A valid serialized prefix producing a witness never reads a later suffix.
Each continuation rewrites it once. The multiplier is fixed before the suffix
is supplied and is strictly below the starting counter. -/
theorem witness_prefix (ticks : Bits) (rs : Queue k) (z : Fin k → ℤ) (u : ℕ)
    (hr : QueueGuard.loop k ticks (encode rs) = some (some z, u)) :
    ∃ j, j < CounterBits.value ticks ∧ ∀ tail,
      QueueGuard.loop k ticks (encode rs ++ tail) =
        some (some z,u+j*(4*tail.length)) := by
  induction hj : CounterBits.value ticks using Nat.strong_induction_on generalizing ticks rs u with
  | h m ih =>
    cases rs with
    | nil =>
      change QueueGuard.loop _ _ [] = _ at hr
      rw [QueueGuard.nil] at hr
      simp at hr
    | cons r rs =>
      obtain ⟨i,_,he⟩ := next_record r
      have henc : encode (r :: rs) = record r ++ encode rs := rfl
      rw [henc,he] at hr
      cases hd : QueueDebit.debit ticks with
      | none => simp [hd] at hr
      | some b =>
        obtain ⟨ys,d⟩ := b
        have hlt := QueueDebit.decreases hd
        rw [hj] at hlt
        cases hv : ResidualAnswer.visit r with
        | none => simp [hd,hv] at hr
        | some a =>
          obtain ⟨a,t⟩ := a
          cases a with
          | found x =>
            refine ⟨0,by omega,?_⟩
            intro tail
            rw [henc,List.append_assoc,he]
            simpa [hd,hv] using hr
          | next ts =>
            have ha : encode (ts ++ rs) = encode ts ++ encode rs := by simp [encode]
            cases hb : QueueGuard.loop k ys (encode (ts ++ rs)) with
            | none =>
              rw [ha] at hb
              simp [hd,hv,hb] at hr
            | some b =>
              obtain ⟨a,v⟩ := b
              have hb' := hb
              rw [ha] at hb'
              simp only [hd,hv,Option.bind_eq_bind,Option.bind_some,hb',
                Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hr
              obtain ⟨rfl,rfl⟩ := hr
              obtain ⟨j,hj',hs⟩ := ih _ hlt ys (ts ++ rs) v hb rfl
              refine ⟨j+1,by omega,?_⟩
              intro tail
              have hh := hs tail
              rw [ha,List.append_assoc] at hh
              rw [henc,List.append_assoc,he]
              simp only [hd,hv,Option.bind_eq_bind,Option.bind_some,hh,
                Option.pure_def,Option.some.injEq,Prod.mk.injEq,List.length_append,
                Nat.succ_mul,Nat.mul_add]
              constructor
              · trivial
              · omega

/-- Exhausting the serialized prefix leaves a fixed residual counter.
The three steps that observe the empty queue are replaced by the
execution on the suffix with exactly that counter. -/
theorem empty_prefix (ticks : Bits) (rs : Queue k) (u : ℕ)
    (hr : QueueGuard.loop k ticks (encode rs) = some (none, u)) :
    ∃ rem, ∃ j b : ℕ, CounterBits.value rem + j = CounterBits.value ticks ∧ u = b+3 ∧
      ∀ tail, QueueGuard.loop k ticks (encode rs ++ tail) =
        (QueueGuard.loop k rem tail).map (fun a ↦ (a.1,b+j*(4*tail.length)+a.2)) := by
  induction hj : CounterBits.value ticks using Nat.strong_induction_on generalizing ticks rs u with
  | h m ih =>
    cases rs with
    | nil =>
      change QueueGuard.loop _ _ [] = _ at hr
      rw [QueueGuard.nil] at hr
      have hu := (Prod.mk.inj (Option.some.inj hr)).2
      refine ⟨ticks,0,0,hj,hu.symm,?_⟩
      intro tail
      simp [encode]
    | cons r rs =>
      obtain ⟨i,_,he⟩ := next_record r
      have henc : encode (r :: rs) = record r ++ encode rs := rfl
      rw [henc,he] at hr
      cases hd : QueueDebit.debit ticks with
      | none => simp [hd] at hr
      | some b =>
        obtain ⟨ys,d⟩ := b
        have hlt := QueueDebit.decreases hd
        have hc : CounterBits.value ticks = CounterBits.value ys + 1 := by
          rw [QueueDebit.result,Option.map_eq_some_iff] at hd
          obtain ⟨p,hp,hp'⟩ := hd
          rw [← (Prod.mk.inj hp').1]
          exact (CounterBits.spec hp).1
        rw [hj] at hlt
        cases hv : ResidualAnswer.visit r with
        | none => simp [hd,hv] at hr
        | some a =>
          obtain ⟨a,t⟩ := a
          cases a with
          | found x => simp [hd,hv] at hr
          | next ts =>
            have ha : encode (ts ++ rs) = encode ts ++ encode rs := by simp [encode]
            cases hb : QueueGuard.loop k ys (encode (ts ++ rs)) with
            | none =>
              rw [ha] at hb
              simp [hd,hv,hb] at hr
            | some b =>
              obtain ⟨a,v⟩ := b
              have hb' := hb
              rw [ha] at hb'
              simp only [hd,hv,Option.bind_eq_bind,Option.bind_some,hb',
                Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hr
              obtain ⟨rfl,rfl⟩ := hr
              obtain ⟨rem,j,b0,hj',hb0,hs⟩ := ih _ hlt ys (ts ++ rs) v hb rfl
              refine ⟨rem,j+1,4+d+i+t+QueueOutput.debit ts []+4*(encode rs).length+b0,
                by omega,by omega,?_⟩
              intro tail
              have hh := hs tail
              rw [ha,List.append_assoc] at hh
              rw [henc,List.append_assoc,he]
              cases hn : QueueGuard.loop k rem tail with
              | none => simp [hd,hv,hh,hn]
              | some b =>
                obtain ⟨a,w⟩ := b
                simp [hd,hv,hh,hn,Nat.succ_mul,Nat.mul_add]
                omega

end FlatnessBits.QueueTrace
