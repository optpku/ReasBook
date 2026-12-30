/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionCost

/-! Return the rational value of a word computation and its arithmetic
instruction count. Decoding, normalization and tabulation are outside that count. -/
namespace FlatnessBits.FractionValue
open FractionExpr

def eval (e : Expr) : Option (ℚ × ℕ) := do
  let (a,b,t) ← FractionEval.eval (weight e) e
  return (Rat.divInt (Binary.decode a) (Binary.decode b), t)

theorem execution (e : Expr) :
    eval e = some (val e, FractionEval.charge (weight e) e) := by
  obtain ⟨hn,hd⟩ := fits e
  simp [eval, FractionEval.execution e _ le_rfl, Binary.decode_word _ _ hn,
    Binary.decode_word _ _ hd, value]

theorem bound (e : Expr) :
    FractionEval.charge (weight e) e ≤ FractionCost.limit (weight e) := by
  rw [← FractionCost.closed]
  exact (FractionCost.charge_bound e _ le_rfl).trans (Nat.le_add_right _ _)

/-- Traverse indices in order. A failed subcall propagates to the whole table. -/
def tabulate {α : Type} : (n : ℕ) → (Fin n → Option (α × ℕ)) → Option ((Fin n → α) × ℕ)
  | 0, _ => some (Fin.elim0, 0)
  | n+1, f => do
    let (x,t) ← f 0
    let (xs,u) ← tabulate n (fun i ↦ f i.succ)
    return (Fin.cons x xs, t+u)

theorem tabulate_spec {α : Type} (n : ℕ) (f : Fin n → Option (α × ℕ))
    (g : Fin n → α) (t : Fin n → ℕ) (h : ∀ i, f i = some (g i, t i)) :
    tabulate n f = some (g, ∑ i, t i) := by
  induction n with
  | zero =>
    rw [tabulate, show (∑ i, t i) = 0 by simp]
    exact congrArg (fun v ↦ some (v, 0)) (Subsingleton.elim _ _)
  | succ n ih =>
    have ht := ih (fun i ↦ f i.succ) (fun i ↦ g i.succ) (fun i ↦ t i.succ) (fun i ↦ h i.succ)
    have hg : Fin.cons (g 0) (fun i : Fin n ↦ g i.succ) = g := by
      funext i
      cases i using Fin.cases <;> simp
    simp only [tabulate, h 0, ht, Option.bind_eq_bind, Option.bind_some, hg, Fin.sum_univ_succ]
    rfl

end FlatnessBits.FractionValue
