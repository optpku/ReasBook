/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ClockCall
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SolverQueue
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueLimit

/-! Replace the host evaluation of the ellipsoid solver budget by a
program producing a disposable unary tape. Relate the new step to the
old one so that the geometric descent proof applies without change. -/
namespace FlatnessBits.ClockStep
open LiftPath Polynomial
variable {k : ℕ}

def visit (cs : List ℕ) (code : Program) (r : Residual k) :
    Option (BranchStep.Result k × ℕ) := do
  let xs ← r.ellipsoid
  let (ys, t) ← ClockCall.call cs code xs
  let (a, v) ← CertificateReader.read r.s.n ys
  let (y, w) ← BranchResponse.dispatch r a
  return (y, t + v + w)

theorem simulate (cs : List ℕ) (code : Program) (r : Residual k) {xs : Bits}
    (hx : r.ellipsoid = some xs) {y t}
    (ht : ResidualMachine.run r code (ClockDigits.value cs xs.length) = some (y, t)) :
    ∃ u, visit cs code r = some (y, u) ∧
      (ClockCall.prepare cs xs).2 + t ≤ u ∧ u ≤ (ClockCall.prepare cs xs).2 + 2*t := by
  rw [ResidualMachine.run, hx] at ht
  rw [visit, hx]
  simp only [Option.bind_eq_bind, Option.bind_some] at ht ⊢
  rw [ClockCall.exact_call]
  cases h : run code xs (ClockDigits.value cs xs.length) with
  | none => simp [h] at ht
  | some z =>
    obtain ⟨ys, i⟩ := z
    cases hc : CertificateReader.read r.s.n ys with
    | none => simp [h, hc] at ht
    | some z =>
      obtain ⟨a, v⟩ := z
      cases hd : BranchResponse.dispatch r a with
      | none => simp [h, hc, hd] at ht
      | some z =>
        obtain ⟨e, w⟩ := z
        simp only [h, hc, hd, Option.bind_some, Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        refine ⟨(ClockCall.prepare cs xs).2 + 2*i + v + w, ?_, by omega, by omega⟩
        simp [hc, hd]

def Fits (s : Solver) (cs : List ℕ) :=
  ∀ n, ClockDigits.value cs n = s.bound.eval n

theorem certified (k : ℕ) (s : Solver) (cs : List ℕ) (hf : Fits s cs) :
    ∃ p : Polynomial ℕ, ∀ r : Residual k,
    r.ready → 0 < r.s.n → EllipsoidCorrect s r.s.n →
    ∃ xs y t u, r.ellipsoid = some xs ∧
      ResidualMachine.run r s.code (s.bound.eval xs.length) = some (y, t) ∧
      visit cs s.code r = some (y, u) ∧ BranchStep.sound r y ∧
      u + BranchStep.payload y ≤ p.eval r.costSize := by
  obtain ⟨p, hp⟩ := ResidualMachine.certified k s
  obtain ⟨q, hq⟩ := ClockCall.cost cs
  refine ⟨q + 2*p, ?_⟩
  intro r hr hn he
  obtain ⟨xs, y, t, hx, ht, hy, hb⟩ := hp r hr hn he
  obtain ⟨u, hu, _, hc⟩ := simulate cs s.code r hx (y := y) (t := t) (by rw [hf]; exact ht)
  refine ⟨xs, y, t, u, hx, ht, hu, hy, ?_⟩
  have hl : xs.length ≤ r.costSize := by
    rw [Residual.costSize, hx]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  have hq' := (hq xs).2.2.trans (evalMono q hl)
  rw [eval_add, eval_mul, eval_ofNat]
  omega

end FlatnessBits.ClockStep
