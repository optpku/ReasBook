/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LiveSearch

/-! Exercise 9.10. Count actual nonempty visits, including a final
successful hit. Keep the unprocessed frontier at that hit. -/
namespace FlatnessBits.LiveVisits
open BranchTape LiftPath FrontierWeight ResidualStorage TapeEnd
variable {k m : ℕ}

inductive Trace : Bits → Queue k → TapeEnd.Answer k → ℕ → ℕ → Queue k → Prop
  | empty {w g} (he : StreamEntry.step k w [] = some (.stop,g)) :
      Trace w [] none g 0 []
  | hit {w r rs g x} (he : StreamEntry.step k w (encode (r :: rs)) = some (.found x,g))
      (hx : x ∈ r.image) :
      Trace w (r :: rs) (some x) g 1 rs
  | next {w y r rs ts g a u i rest}
      (he : StreamEntry.step k w (encode (r :: rs)) = some (.next y ts (encode rs),g))
      (hd : CounterBits.value w = CounterBits.value y + 1)
      (hm : BranchProgress.Move (r :: rs) (ts ++ rs))
      (hl : live (ts ++ rs))
      (h : Trace y (ts ++ rs) a u i rest) :
      Trace w (r :: rs) a (g + QueueOutput.debit ts rs + u) (i + 1) rest

theorem exists_trace (rs : Queue k) (w : Bits) (hl : live rs)
    (hb : total rs ≤ CounterBits.value w) :
    ∃ a t i rest, Trace w rs a t i rest := by
  induction hj : CounterBits.value w generalizing w rs with
  | zero =>
    cases rs with
    | nil =>
      obtain ⟨_, _, he⟩ := StreamEntry.terminal k w
      exact ⟨_, _, _, _, .empty he⟩
    | cons r rs =>
      change weight r.s.n + total rs ≤ _ at hb
      have := positive r.s.n
      omega
  | succ j ih =>
    cases rs with
    | nil =>
      obtain ⟨_, _, he⟩ := StreamEntry.terminal k w
      exact ⟨_, _, _, _, .empty he⟩
    | cons r rs =>
      have hp : 0 < CounterBits.value w := by omega
      obtain ⟨_, hc⟩ := QueueDebit.certified
      obtain ⟨y, d, hy, hd, _⟩ := hc w hp
      obtain ⟨hr, hn⟩ := hl r List.mem_cons_self
      obtain ⟨_, hv⟩ := ResidualAnswer.certified k
      obtain ⟨v, t, ht, hs, hm, _⟩ := hv r hr hn
      have ha := CursorEntry.account hy r (encode rs)
      dsimp only at ha
      rw [ht] at ha
      obtain ⟨_, _, _, _, hc', _⟩ := ha
      obtain ⟨g, he, _⟩ := StreamEntry.success (r := r) (rs := rs) hp hc'
      cases v with
      | found z => exact ⟨_, _, _, _, .hit he hs⟩
      | next ts =>
        obtain ⟨hl', hm', hd'⟩ := hm rs ts hl rfl
        obtain ⟨a, u, i, rest, hi⟩ := ih (ts ++ rs) y hl' (by omega) (by omega)
        exact ⟨_, _, _, _, .next he hd hm' hl' hi⟩

theorem valid_bound (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
    {w rs a t i rest} (h : Trace (k := k) w rs a t i rest) (hc : PendingBranch.Covers A b rs) :
    valid A b a ∧ total rest + i ≤ total rs ∧ (a = none → rest = []) := by
  induction h with
  | empty => exact ⟨PendingBranch.infeasible A b hc, le_rfl, fun _ ↦ rfl⟩
  | @hit w r rs g x he hx =>
    refine ⟨hc.1 (Set.mem_iUnion₂.mpr ⟨r, List.mem_cons_self, hx⟩), ?_, by simp⟩
    change total rs + 1 ≤ weight r.s.n + total rs
    have := positive r.s.n
    omega
  | next he hd hm hl h ih =>
    obtain ⟨hc', hlt⟩ := BranchProgress.progress A b hm hc
    obtain ⟨ha, hi, hr⟩ := ih hc'
    exact ⟨ha, by omega, hr⟩

theorem executes {w rs a t i rest} (h : Trace (k := k) w rs a t i rest)
    (hl : live rs) (hb : total rs ≤ CounterBits.value w) :
    StreamQueue.process k w (encode rs) = some (a,t) := by
  induction h with
  | @empty w g he =>
    rw [show encode ([] : Queue k) = [] from rfl]
    unfold StreamQueue.process
    cases CounterBits.value w <;> rw [StreamQueue.loop, he] <;> rfl
  | @hit w r rs g x he hx =>
    have hp : 0 < CounterBits.value w :=
      ((positive r.s.n).trans_le (Nat.le_add_right _ (total rs))).trans_le hb
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [StreamQueue.process, hj, StreamQueue.loop, he]
    rfl
  | @next w y r rs ts g a u i rest he hd hm hl' h ih =>
    obtain ⟨_, _, _, _, hlt⟩ := LiveQueue.children hl (by omega) he
    have hx := ih hl' (by omega)
    unfold StreamQueue.process at hx
    rw [StreamQueue.process, hd, StreamQueue.loop, he]
    simp only [Option.bind_eq_bind, Option.bind_some, QueueOutput.stored, hx, Option.pure_def]

def Account : DescentResult.Result k → TapeEnd.Answer k → ℕ → ℕ → Prop
  | .infeasible, a, u, i => a = none ∧ u = 0 ∧ i = 0
  | .found z, a, u, i => a = some z ∧ u = 0 ∧ i = 0
  | .pending r, a, u, i =>
    ∃ t rest, Trace (QueueLimit.limit k).bits [r] a t i rest ∧
      total rest + i ≤ weight k ∧ (a = none → rest = []) ∧
      u = QueueOutput.debit [r] [] + t + (QueueLimit.limit k).bits.length + 2

theorem from_input (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
    {e : DescentResult.Result k} {d : ℕ}
    (hd : DescentInput.run (system A b) = some (⟨k, e⟩, d)) :
    ∃ a u i, LiveSearch.resume e (LiveSearch.initial hd) = some (a,u) ∧
      valid A b a ∧ Account e a u i ∧ i ≤ weight k := by
  have hs := DescentInput.valid A b hd
  cases e with
  | infeasible => exact ⟨none, 0, 0, rfl, hs, ⟨rfl,rfl,rfl⟩, Nat.zero_le _⟩
  | found z => exact ⟨some z, 0, 0, rfl, hs, ⟨rfl,rfl,rfl⟩, Nat.zero_le _⟩
  | pending r =>
    have hl : live [r] := by
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact ⟨hs.2.2.1.1, hs.1⟩
    have hb : total [r] ≤ CounterBits.value (QueueLimit.limit k).bits := by
      rw [CounterBits.bits]
      exact (initial r).trans (QueueLimit.enough k)
    obtain ⟨a, t, i, rest, ht⟩ := exists_trace _ _ hl hb
    obtain ⟨hv, hi, hr⟩ := valid_bound A b ht (PendingBranch.start A b hs.2.2.1)
    have hc := hi.trans (initial r)
    have he := executes ht hl hb
    refine ⟨a, QueueOutput.debit [r] [] + t + ((QueueLimit.limit k).bits.length + 2),
      i, ?_, hv, ⟨t, rest, ht, hc, hr, by omega⟩, by omega⟩
    rw [LiveSearch.debit, StreamSearch.resume, (FramedSearch.serialization r).1]
    simp only [Option.bind_eq_bind, he, Option.bind_some, Option.pure_def, Option.map_some,
      LiveSearch.charge]

/-- The same computation witnesses the answer, the number of live visits,
the frontier bound, and the polynomial subtotal. -/
theorem textbook (k : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ e d a u i, DescentInput.run (system A b) = some (⟨k, e⟩, d) ∧
      Account e a u i ∧ i ≤ weight k ∧ valid A b a ∧
      LiveSearch.run (system A b) =
        some (TapeReplay.encode a, d + u + (QueueWitness.emit a).2) ∧
      d + u + (QueueWitness.emit a).2 + (TapeReplay.encode a).length ≤
        p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := LiveSearch.certified k
  obtain ⟨_, hd⟩ := DescentInput.textbook k
  refine ⟨p, ?_⟩
  intro m A b
  obtain ⟨e, d, he, _⟩ := hd A b
  obtain ⟨a, u, i, hu, hv, hi, hw⟩ := from_input A b he
  rw [LiveSearch.debit] at hu
  obtain ⟨⟨x, s⟩, hx, hg⟩ := Option.map_eq_some_iff.mp hu
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
  obtain ⟨w, hy, _⟩ := QueueWitness.written x
  have hr : LiveSearch.run (system A b) =
      some (TapeReplay.encode x, d + (s + LiveSearch.charge e) + (QueueWitness.emit x).2) := by
    rw [LiveSearch.accounting, he]
    simp only [Option.bind_eq_bind, Option.bind_some, hx, hy, Option.pure_def]
    congr 2
    omega
  refine ⟨e, d, x, s + LiveSearch.charge e, i, he, hi, hw, hv, hr, ?_⟩
  obtain ⟨_, _, h, _, _, hle⟩ := hp A b
  have eq := Prod.mk.inj (Option.some.inj (hr.symm.trans h))
  rw [eq.1,eq.2]
  exact hle

end FlatnessBits.LiveVisits
