/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowStream

/-! Converse for arbitrary streams. No matrix row or right-hand side
suffix can remain after a successful read. This concerns the two payloads
only, independently of how a header was generated. -/
namespace FlatnessBits.RowCompletion
open ReadSystem RowStream

theorem consumed {n f : ℕ} {a b : Bits} {s : QueuePrefix.Rows n} {t : ℕ}
    (h : loop n f a b = some (s, t)) :
    s.1 < f ∧ ∃ u w,
      many (many ReducedInput.fraction n) s.1 a = some ((fun i ↦ s.2.1 i), [], u) ∧
      many ReducedInput.fraction s.1 b = some (s.2.2, [], w) ∧
      t = u + w + (4 * s.1 + 6) := by
  induction f generalizing a b s t with
  | zero => cases h
  | succ f ih =>
    cases b with
    | nil =>
      cases a with
      | nil =>
        rw [loop, QueueGuard.empty] at h
        simp only [Option.bind_eq_bind, Option.bind_some, if_true,
          Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Nat.succ_pos _, 0, 0, rfl, rfl, rfl⟩
      | cons a as' =>
        rw [loop, QueueGuard.empty] at h
        simp [QueueGuard.occupied (List.cons_ne_nil a as')] at h
    | cons b bs =>
      rw [loop, QueueGuard.occupied (List.cons_ne_nil b bs)] at h
      simp only [Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, if_false] at h
      obtain ⟨⟨q, ys, l⟩, hq, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨v, xs, i⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨⟨m, A, rhs⟩, j⟩, hr, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hm, u, w, hu, hw, hj⟩ := ih hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      refine ⟨Nat.succ_lt_succ hm, i + u, l + w, ?_, ?_, ?_⟩
      · dsimp only
        dsimp only at hu
        rw [many]
        simp only [Option.bind_eq_bind, Option.bind_some, hv, hu, Option.pure_def]
        rfl
      · dsimp only
        dsimp only at hw
        rw [many]
        simp only [Option.bind_eq_bind, Option.bind_some, hq, hw, Option.pure_def]
      · dsimp only at hj ⊢
        omega

theorem complete {n m : ℕ} {a b : Bits} {A : Matrix (Fin m) (Fin n) ℚ}
    {rhs : Fin m → ℚ} {t : ℕ} :
    RowStream.read n a b = some (⟨m, A, rhs⟩, t) ↔
      m ≤ b.length ∧ ∃ u w,
      many (many ReducedInput.fraction n) m a = some ((fun i ↦ A i), [], u) ∧
      many ReducedInput.fraction m b = some (rhs, [], w) ∧ t = u + w + (4 * m + 6) := by
  rw [RowStream.read_eq]
  constructor
  · intro h
    obtain ⟨hm, h'⟩ := consumed h
    exact ⟨Nat.le_of_lt_succ hm, h'⟩
  · rintro ⟨hm, u, w, hu, hw, rfl⟩
    exact synchronized hu hw (Nat.lt_succ_of_le hm)

end FlatnessBits.RowCompletion
