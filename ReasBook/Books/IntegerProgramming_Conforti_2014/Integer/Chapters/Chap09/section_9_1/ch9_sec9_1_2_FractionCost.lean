/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionEval

/-! Uniform bounds for instruction counts of the arithmetic subprograms.
The polynomial argument is the actual expression weight. -/
namespace FlatnessBits.FractionCost
open FractionExpr FractionEval FractionOps

def node (w : ℕ) := 4*timesCost w + plusCost w + 2*(3*w+4)
def limit (w : ℕ) := 12*w^4 + 39*w^3 + 41*w^2 + 14*w + 3

theorem closed (w : ℕ) : w * node w + (w+3) = limit w := by
  unfold node limit timesCost plusCost WordFrame.budget FrameAdder.budget Binary.doubleCost
  ring

theorem mono : Monotone limit := by
  intro x y h
  unfold limit
  gcongr

theorem charge_bound (e : Expr) (w : ℕ) (h : weight e ≤ w) :
    charge w e ≤ weight e * node w := by
  induction e with
  | lit q =>
    rw [charge,weight]
    rw [weight,EncodingSize.rational_eq] at h
    calc
      _ ≤ node w := by
        simp only [loadCost,Int.natAbs_natCast,node]
        omega
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  | add x y hx hy | sub x y hx hy | mul x y hx hy =>
    rw [weight] at h
    have hl := Nat.add_le_add (hx (by omega)) (hy (by omega))
    rw [charge,weight,Nat.add_mul,Nat.add_mul]
    apply Nat.add_le_add hl
    all_goals
      simp only [node, sumCost, diffCost, mulCost, loadCost,
        show (-1 : ℤ).natAbs.size = 1 by decide]
      omega

theorem bound (e : Expr) : steps e ≤ limit (weight e) := by
  rw [steps, ← closed]
  exact Nat.add_le_add_right (charge_bound e _ le_rfl) _

def run : List Expr → Option (Bool × ℕ)
  | [] => some (true, 0)
  | e :: es => do
    let (ok,t) ← test e
    let (rest,u) ← run es
    return (ok && rest,t+u)

theorem execution (es : List Expr) :
    run es = some (es.all (fun e ↦ decide (0 ≤ val e)), (es.map steps).sum) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [run,test_spec,ih]

theorem sum_bound (es : List Expr) (w : ℕ) (h : ∀ e ∈ es, weight e ≤ w) :
    (es.map steps).sum ≤ es.length * limit w := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (_ * _)]
    exact Nat.add_le_add ((bound e).trans (mono (h e (by simp))))
      (ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)))

end FlatnessBits.FractionCost
