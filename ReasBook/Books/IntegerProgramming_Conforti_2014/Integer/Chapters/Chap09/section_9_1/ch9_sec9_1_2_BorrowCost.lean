/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueDebit

/-! Exact cumulative cost of binary countdown. Populations telescope,
including when the word has leading zeroes or the search ends early. -/
namespace FlatnessBits.BorrowCost

def ones : Bits → ℕ
  | [] => 0
  | false :: xs => ones xs
  | true :: xs => ones xs + 1

theorem ones_le (xs : Bits) : ones xs ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons b xs ih => cases b <;> rw [ones, List.length_cons] <;> omega

private theorem charge {xs ys : Bits} (h : CounterBits.pred xs = some ys) (k : ℕ) :
    CounterProgram.charge xs k + 2 * ones xs =
      2 * xs.length + 5 + 2 * ones ys + 2 * k := by
  induction xs generalizing k ys with
  | nil => simp [CounterBits.pred] at h
  | cons b xs ih =>
    cases b with
    | true =>
      simp only [CounterBits.pred, Option.some.injEq] at h
      subst ys
      simp only [ones, CounterProgram.charge, List.length_cons]
      omega
    | false =>
      rw [CounterBits.pred, Option.map_eq_some_iff] at h
      obtain ⟨zs, hz, rfl⟩ := h
      have := ih hz (k + 1)
      simp only [ones, CounterProgram.charge, List.length_cons]
      omega

theorem single {xs ys : Bits} {t : ℕ} (h : QueueDebit.debit xs = some (ys, t)) :
    ys.length = xs.length ∧ t + 2 * ones xs = 2 * xs.length + 5 + 2 * ones ys := by
  rw [QueueDebit.result, Option.map_eq_some_iff] at h
  obtain ⟨zs, hz, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨(CounterBits.spec hz).2, by simpa [CounterProgram.cost] using charge hz 0⟩

def spend : ℕ → Bits → Option (Bits × ℕ)
  | 0, xs => some (xs, 0)
  | n+1, xs => do
    let (ys, t) ← QueueDebit.debit xs
    let (zs, u) ← spend n ys
    return (zs, t + u)

theorem total (n : ℕ) (xs : Bits) (h : n ≤ CounterBits.value xs) :
    ∃ ys t, spend n xs = some (ys, t) ∧
      CounterBits.value xs = CounterBits.value ys + n ∧ ys.length = xs.length ∧
      t + 2 * ones xs = n * (2 * xs.length + 5) + 2 * ones ys ∧
      t ≤ n * (2 * xs.length + 5) + 2 * xs.length := by
  induction n generalizing xs with
  | zero => exact ⟨xs, 0, rfl, rfl, rfl, by simp, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨_, hp⟩ := QueueDebit.certified
    obtain ⟨ys, t, ht, hy, _, _⟩ := hp xs (by omega)
    obtain ⟨hl, he⟩ := single ht
    obtain ⟨zs, u, hu, hz, hw, hc, _⟩ := ih ys (by omega)
    rw [hl] at hc
    have hb := ones_le zs
    refine ⟨zs, t + u, ?_, by omega, hw.trans hl, ?_, ?_⟩
    · rw [spend, ht]
      simp [hu]
    · rw [Nat.succ_mul n]
      omega
    · rw [Nat.succ_mul n]
      omega

theorem exhausted (n : ℕ) (xs : Bits) :
    spend n xs = none ↔ CounterBits.value xs < n := by
  induction n generalizing xs with
  | zero => simp [spend]
  | succ n ih =>
    rw [spend, QueueDebit.result]
    cases h : CounterBits.pred xs with
    | none => simp [CounterBits.zero.mp h]
    | some ys =>
      have hv := (CounterBits.spec h).1
      specialize ih ys
      cases he : spend n ys <;> simp [he] at ih ⊢ <;> omega

end FlatnessBits.BorrowCost
