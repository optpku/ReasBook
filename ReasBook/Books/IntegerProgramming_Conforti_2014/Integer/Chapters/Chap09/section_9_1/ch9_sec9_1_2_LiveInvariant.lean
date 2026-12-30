/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StreamSearch

/-! A live queue invariant on serialized words. A successful recursive
event replaces the first residual by its actual children. The sum of
their weights is strictly smaller. Only the words are runtime data. -/
namespace FlatnessBits.LiveQueue
open LiftPath BranchTape ResidualStorage FrontierWeight
variable {k : ℕ} {ticks xs ys tail : Bits} {ts : Queue k} {g : ℕ}

def Ready (k : ℕ) (ticks xs : Bits) : Prop :=
  ∃ rs : Queue k, xs = encode rs ∧ live rs ∧ total rs ≤ CounterBits.value ticks

theorem start (r : Residual k) (hr : r.ready) (hn : 0 < r.s.n) :
    Ready k (QueueDebit.initial k).1 (QueueOutput.store [r] []).1 := by
  rw [QueueDebit.written, (FramedSearch.serialization r).1]
  refine ⟨[r], rfl, fun v hv ↦ ?_, ?_⟩
  · rw [List.mem_singleton.mp hv]
    exact ⟨hr, hn⟩
  · dsimp only
    rw [CounterBits.bits]
    exact (initial r).trans (QueueLimit.enough k)

theorem zero (h : Ready k ticks xs) (hz : CounterBits.value ticks = 0) : xs = [] := by
  obtain ⟨rs, rfl, _, hb⟩ := h
  cases rs with
  | nil => rfl
  | cons r rs =>
    change weight r.s.n + total rs ≤ _ at hb
    have := positive r.s.n
    omega

theorem children {r : Residual k} {rs : Queue k}
    (hl : live (r :: rs)) (hp : 0 < CounterBits.value ticks)
    (hs : StreamEntry.step k ticks (encode (r :: rs)) = some (.next ys ts tail, g)) :
    tail = encode rs ∧ CounterBits.value ticks = CounterBits.value ys + 1 ∧
      live (ts ++ rs) ∧ BranchProgress.Move (r :: rs) (ts ++ rs) ∧
      total (ts ++ rs) < total (r :: rs) := by
  obtain ⟨_, hd⟩ := QueueDebit.certified
  obtain ⟨zs, d, hz, dec, _⟩ := hd ticks hp
  obtain ⟨hr, hn⟩ := hl r List.mem_cons_self
  obtain ⟨_, hv⟩ := ResidualAnswer.certified k
  obtain ⟨y, t, hy, _, progress, _⟩ := hv r hr hn
  have hc := CursorEntry.account hz r (encode rs)
  dsimp only at hc
  rw [hy] at hc
  obtain ⟨_, _, _, _, he, _⟩ := hc
  obtain ⟨_, he', _⟩ := StreamEntry.success (r := r) (rs := rs) hp he
  have heq := (Prod.mk.inj (Option.some.inj (he'.symm.trans hs))).1
  cases y with
  | found z => cases heq
  | next cs =>
    change QueueDispatch.Event.next zs cs (encode rs) = .next ys ts tail at heq
    cases heq
    exact ⟨rfl, dec, progress rs _ hl rfl⟩

theorem advance (h : Ready k ticks xs)
    (hs : StreamEntry.step k ticks xs = some (.next ys ts tail, g)) :
    Ready k ys (QueueOutput.store ts tail).1 ∧ CounterBits.value ticks = CounterBits.value ys + 1 := by
  obtain ⟨rs, rfl, hl, hb⟩ := h
  cases rs with
  | nil =>
    obtain ⟨_, _, he⟩ := StreamEntry.terminal k ticks
    rw [show encode ([] : Queue k) = [] from rfl, he] at hs
    cases hs
  | cons r rs =>
    have hp : 0 < CounterBits.value ticks :=
      ((positive r.s.n).trans_le (Nat.le_add_right _ (total rs))).trans_le hb
    obtain ⟨rfl, hd, hl', _, ht⟩ := children hl hp hs
    rw [QueueOutput.stored]
    exact ⟨⟨ts ++ rs, rfl, hl', by omega⟩, hd⟩

end FlatnessBits.LiveQueue
