/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ResidualMachine
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TapeReplay

namespace FlatnessBits.ResidualMachine
open LiftPath BranchTape Polynomial
variable {k : ℕ}

private theorem feedResult {α β : Type} {x : Option α} {a : α} {f : α → Option β}
    {b : Option β} (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

theorem moves {r : Residual k} {rs ts : Queue k} {xs : Bits} {t : ℕ} (s : Solver)
    (hl : live (r :: rs)) (he : EllipsoidCorrect s r.s.n)
    (hx : r.ellipsoid = some xs)
    (ht : run r s.code (s.bound.eval xs.length) = some (.next ts, t)) :
    live (ts ++ rs) ∧ BranchProgress.Move (r :: rs) (ts ++ rs) ∧
      FrontierWeight.total (ts ++ rs) < FrontierWeight.total (r :: rs) := by
  have hr := hl r List.mem_cons_self
  obtain ⟨p, hp⟩ := BranchResponse.response k
  obtain ⟨q, hq⟩ := CertificateReader.certified
  obtain ⟨ys, c, u, hy, hu, _⟩ := BranchResponse.transport r hr.1 hr.2 s he
  have hxy := Option.some.inj (hy.symm.trans hx)
  subst ys
  obtain ⟨v, hv, _⟩ := hq (BranchResponse.data (r := r) c)
  obtain ⟨y, w, hw, _, _⟩ := hp r hr.1 hr.2 c
  have hres : run r s.code (s.bound.eval xs.length) = some (y, u + v + w) := by
    rw [run]
    refine feedResult hx ?_
    refine feedResult hu ?_
    refine feedResult hv ?_
    exact feedResult hw rfl
  have e := (Prod.mk.inj (Option.some.inj (hres.symm.trans ht))).1
  subst y
  cases c with
  | inl z =>
    change BranchResponse.dispatch r (.inl z.1) = _ at hw
    rw [BranchResponse.dispatch] at hw
    cases hz : r.path.replay z.1 <;> simp [hz] at hw
  | inr d => exact BranchTape.advance hl d hw

end FlatnessBits.ResidualMachine

namespace FlatnessBits.ResidualMachine
open LiftPath BranchTape Polynomial FrontierWeight QueuePolynomial
variable {k : ℕ}

/-- Empty queue means infeasible. Insufficient fuel means no conclusion. -/
def loop (code : Program) (budget : ℕ → ℕ) : ℕ → Queue k → Option (TapeEnd.Answer k × ℕ)
  | _, [] => some (none, 0)
  | 0, _ :: _ => none
  | j + 1, r :: rs => do
    let xs ← r.ellipsoid
    let (y, t) ← run r code (budget xs.length)
    match y with
    | .found z => return (some z, t)
    | .next ts =>
      let (a, u) ← loop code budget j (ts ++ rs)
      return (a, t + u)

/-- Conditional reduction of queue processing to the ellipsoid interface.
The iteration budget and the evaluation of the bound are host inputs. -/
theorem queue (k : ℕ) (s : Solver) :
    ∃ p : Polynomial ℕ, (∀ i, 0 < i → i ≤ k → EllipsoidCorrect s i) →
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
      (j : ℕ) (rs : Queue k), live rs → PendingBranch.Covers A b rs → total rs ≤ j →
    ∃ a t, loop s.code s.bound.eval j rs = some (a, t) ∧ TapeEnd.valid A b a ∧
      t + TapeEnd.output a ≤ (iter p (total rs)).eval (storage rs) := by
  obtain ⟨p, hp⟩ := certified k s
  refine ⟨p, ?_⟩
  intro he m A b j rs
  induction j generalizing rs with
  | zero =>
    intro hl hc hj
    cases rs with
    | nil => exact ⟨none, 0, rfl, PendingBranch.infeasible A b hc, Nat.zero_le _⟩
    | cons r rs =>
      have h : 0 < total (r :: rs) := (positive r.s.n).trans_le (Nat.le_add_right _ _)
      exact (Nat.not_le.mpr h hj).elim
  | succ j ih =>
    intro hl hc hj
    cases rs with
    | nil => exact ⟨none, 0, rfl, PendingBranch.infeasible A b hc, Nat.zero_le _⟩
    | cons r rs =>
      have hr := hl r List.mem_cons_self
      have hs := he _ hr.2 r.path.dimension
      obtain ⟨xs, y, t, hx, ht, hy, hb⟩ := hp r hr.1 hr.2 hs
      have hle : r.costSize ≤ storage (r :: rs) := by rw [cons]; omega
      have cost := hb.trans (evalMono p hle)
      cases y with
      | found z =>
        refine ⟨some z, t, ?_, hc.1 (Set.mem_iUnion₂.mpr ⟨r, List.mem_cons_self, hy⟩), ?_⟩
        · rw [loop]
          refine feedResult hx ?_
          exact feedResult ht rfl
        · have h : 0 < total (r :: rs) := (positive r.s.n).trans_le (Nat.le_add_right _ _)
          have e := pay p (y := 0) (x := storage (r :: rs))
            (t := t + EncodingSize.integerVector z) h
            (by rw [Nat.add_zero]; exact cost.trans (Nat.le_add_left _ _))
          rw [base, Nat.add_zero] at e
          exact e
      | next ts =>
        obtain ⟨hl', hm, hw⟩ := moves s hl hs hx ht
        obtain ⟨hc', _⟩ := BranchProgress.progress A b hm hc
        obtain ⟨a, u, hu, ha, hb'⟩ := ih (ts ++ rs) hl' hc' (by omega)
        refine ⟨a, t + u, ?_, ha, ?_⟩
        · rw [loop]
          refine feedResult hx ?_
          refine feedResult ht ?_
          exact feedResult hu rfl
        · have hstep : t + storage (ts ++ rs) ≤
              storage (r :: rs) + p.eval (storage (r :: rs)) := by
            change t + storage ts ≤ _ at cost
            have : storage rs ≤ storage (r :: rs) := by rw [cons]; omega
            rw [append]
            omega
          rw [Nat.add_assoc]
          exact (Nat.add_le_add_left hb' _).trans (pay p hw hstep)

end FlatnessBits.ResidualMachine

namespace FlatnessBits.ResidualMachine
open LiftPath BranchTape Polynomial FrontierWeight QueuePolynomial TapeEnd
variable {k : ℕ}

def resume (code : Program) (budget : ℕ → ℕ) (j : ℕ) :
    DescentResult.Result k → Option (TapeEnd.Answer k × ℕ)
  | .infeasible => some (none, 0)
  | .found x => some (some x, 0)
  | .pending r => loop code budget j [r]

def search (code : Program) (budget : ℕ → ℕ) (j : ℕ) (xs : Bits) :
    Option (Bits × ℕ) := do
  let (⟨_, e⟩, t) ← DescentInput.run xs
  let (a, u) ← resume code budget j e
  let (ys, w) ← AnswerWriter.run a
  return (ys, t + u + w)

theorem process (k : ℕ) (s : Solver) :
    ∃ f : Polynomial ℕ, (∀ i, 0 < i → i ≤ k → EllipsoidCorrect s i) →
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
      {j : ℕ} {e v}, weight k ≤ j →
    DescentInput.run (system A b) = some (⟨k, e⟩, v) →
    ∃ a t, resume s.code s.bound.eval j e = some (a, t) ∧ valid A b a ∧
      v + t + output a ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := queue k s
  obtain ⟨q, hq⟩ := DescentReplay.cost k
  refine ⟨q + (iter p (weight k)).comp (q + 1), ?_⟩
  intro hs m A b j e v hj ht
  have h := DescentInput.valid A b ht
  have hb := hq A b e v ht
  rw [eval_add, eval_comp, eval_add, eval_one]
  cases e with
  | infeasible => exact ⟨none, 0, rfl, h, hb.trans (Nat.le_add_right _ _)⟩
  | found z =>
    refine ⟨some z, 0, rfl, h, ?_⟩
    rw [Nat.add_zero]
    exact hb.trans (Nat.le_add_right _ _)
  | pending r =>
    have hl : live [r] := by
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact ⟨h.2.2.1.1, h.1⟩
    obtain ⟨a, u, hu, ha, hu'⟩ := hp hs A b j [r] hl
      (PendingBranch.start A b h.2.2.1) ((initial r).trans hj)
    refine ⟨a, u, hu, ha, ?_⟩
    change v + r.costSize ≤ _ at hb
    rw [Nat.add_assoc]
    refine Nat.add_le_add ((Nat.le_add_right _ _).trans hb)
      (hu'.trans (QueuePolynomial.mono p (initial r) ?_))
    rw [cons]
    have : storage ([] : Queue k) = 0 := rfl
    omega

theorem from_input (k : ℕ) (s : Solver) :
    ∃ f : Polynomial ℕ, (∀ i, 0 < i → i ≤ k → EllipsoidCorrect s i) →
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
      {j : ℕ}, weight k ≤ j →
    ∃ a t, search s.code s.bound.eval j (system A b) = some (TapeReplay.encode a, t) ∧
      valid A b a ∧ t + (TapeReplay.encode a).length ≤
        f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := process k s
  obtain ⟨_, hd⟩ := DescentInput.textbook k
  refine ⟨6 * p + 4, ?_⟩
  intro hs m A b j hj
  obtain ⟨e, t, ht, _⟩ := hd A b
  obtain ⟨a, u, hu, ha, hb⟩ := hp hs A b hj ht
  refine ⟨a, t + u + (4 * output a + 3), ?_, ha, ?_⟩
  · rw [search]
    refine feedResult ht ?_
    refine feedResult hu ?_
    exact feedResult (AnswerWriter.execution a) rfl
  · have hlen : (TapeReplay.encode a).length = 2 * output a + 1 := by
      cases a <;> simp [TapeReplay.encode, output, RestoreSize.vector_bits]
    rw [hlen, eval_add, eval_mul, eval_ofNat, eval_ofNat]
    omega

end FlatnessBits.ResidualMachine
