/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BranchCount
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrontierWeight

/-! Number of nonterminal directional expansions, independent of the
coefficients and the row count. This is not a bound for selecting directions. -/
namespace FlatnessBits.BranchProgress
open LiftPath FrontierWeight PendingBranch
variable {k m : ℕ}

inductive Move : List (Residual k) → List (Residual k) → Prop
  | step (r : Residual k) (rs ts : List (Residual k)) (t : ℕ)
      (hc : IsCompact (rational_matrix_polyhedron r.s.A r.s.b)) (hn : 0 < r.s.n)
      (d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b))
      (he : BranchStep.run r d.1 = some (.next ts, t)) : Move (r :: rs) (ts ++ rs)

theorem progress (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
    {rs ts : List (Residual k)} (h : Move rs ts) (ha : Covers A b rs) :
    Covers A b ts ∧ total ts < total rs := by
  cases h with
  | step r rest ys t hc hn d he =>
    obtain ⟨_, hp⟩ := BranchStep.certified k
    obtain ⟨y, _, hy, hv, _⟩ := hp r hc hn d
    have e : y = .next ys := (Prod.mk.inj (Option.some.inj (hy.symm.trans he))).1
    subst y
    exact ⟨PendingBranch.replace A b ha hv.1,
      FrontierWeight.drop r rest ys hn (fun z hz ↦ (hv.2 z hz).2.2) (BranchCount.next r hc hn d he)⟩

inductive Steps : List (Residual k) → List (Residual k) → ℕ → Prop
  | stop (rs) : Steps rs rs 0
  | add {rs ts us i} : Move rs ts → Steps ts us i → Steps rs us (i + 1)

theorem bound (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
    {rs ts : List (Residual k)} {i : ℕ} (h : Steps rs ts i) (ha : Covers A b rs) :
    Covers A b ts ∧ total ts + i ≤ total rs := by
  induction h with
  | stop => exact ⟨ha, le_rfl⟩
  | add h _ ih =>
    obtain ⟨hb, hl⟩ := progress A b h ha
    obtain ⟨hc, hi⟩ := ih hb
    exact ⟨hc, by omega⟩

theorem from_input (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
    {r : Residual k} {t i : ℕ} {ts : List (Residual k)}
    (ht : DescentInput.run (system A b) = some (⟨k, .pending r⟩, t))
    (h : Steps [r] ts i) :
    i ≤ weight k ∧ Covers A b ts ∧
      (ts = [] → ¬ contains_integral_point (rational_matrix_polyhedron A b)) := by
  have hr := (DescentInput.valid A b ht).2.2.1
  obtain ⟨ha, hb⟩ := bound A b h (start A b hr)
  exact ⟨(Nat.le_add_left _ _).trans (hb.trans (initial r)), ha,
    fun he ↦ infeasible A b (he ▸ ha)⟩

end FlatnessBits.BranchProgress
