/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoutedColumn
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FlagBudget

/-! Produce each entry of the next system directly from the routed records.
The host still orchestrates the calls and assembles the resulting table. -/
namespace FlatnessBits.RoutedTable
open FractionExpr FractionValue ProjectionRoute RoutedValues
variable {m n k : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def expression (pair : Bool) (a c x y : ℚ) : Expr :=
  if pair then .sub (.mul (.lit a) (.lit y)) (.mul (.lit c) (.lit x)) else .lit x

theorem entry (j : Option (Fin (n + 1))) (i : Fin (Projection.rows A).length) :
    expression ((Projection.rows A).get i).isLeft
      (operands A b true (some (Fin.last n)) i) (operands A b false (some (Fin.last n)) i)
      (operands A b true j i) (operands A b false j i) =
    ProjectionEntry.entry A (value A b j) ((Projection.rows A).get i) := by
  unfold operands
  rcases (Projection.rows A).get i with ⟨_,_⟩ | _ <;> rfl

def col (j : Option (Fin (n + 1))) (xs : Bits) (flags : Fin k → Bool) (a c : Fin k → ℚ) :
    Option ((Fin k → ℚ) × ℕ) := do
  let (x,t) ← column true j k xs
  let (y,u) ← column false j k xs
  let (v,w) ← tabulate k fun i ↦ ReducedValue.eval (expression (flags i) (a i) (c i) (x i) (y i))
  return (v,t+u+w)

noncomputable def fee (j : Option (Fin (n + 1))) (x : ℕ) :=
  budget (program true j) x + budget (program false j) x

theorem col_spec (j : Option (Fin (n + 1))) : ∃ t,
    col j (system A b) (Sum.isLeft ∘ (Projection.rows A).get)
      (operands A b true (some (Fin.last n))) (operands A b false (some (Fin.last n))) =
      some (fun i ↦ Projection.combine A (value A b j) ((Projection.rows A).get i),t) ∧
    t ≤ fee j (system A b).length +
      ReducedTable.colCost A (Projection.rows A) (value A b j) := by
  obtain ⟨t,ht,hb⟩ := column_spec A b true j
  obtain ⟨u,hu,hc⟩ := column_spec A b false j
  refine ⟨t+u+_,?_,Nat.add_le_add_right (Nat.add_le_add hb hc) _⟩
  have he := ReducedTable.col_spec A (Projection.rows A) (value A b j)
  unfold ReducedTable.col at he
  simp only [col,ht,hu,Option.bind_eq_bind,Option.bind_some,Function.comp_apply,entry,he]
  rfl

theorem bounded {α : Type} (f : Fin n → Option (α × ℕ)) (g : Fin n → α) (c : Fin n → ℕ)
    (h : ∀ i, ∃ t, f i = some (g i, t) ∧ t ≤ c i) :
    ∃ t, tabulate n f = some (g,t) ∧ t ≤ ∑ i, c i := by
  induction n with
  | zero =>
    refine ⟨0,?_,Nat.zero_le _⟩
    rw [tabulate,show (Fin.elim0 : Fin 0 → α) = g from Subsingleton.elim _ _]
  | succ n ih =>
    obtain ⟨t,ht,hc⟩ := h 0
    obtain ⟨u,hu,hd⟩ := ih (f ∘ Fin.succ) (g ∘ Fin.succ) (c ∘ Fin.succ) (fun i ↦ h i.succ)
    rw [Fin.sum_univ_succ]
    refine ⟨t+u,?_,Nat.add_le_add hc hd⟩
    simp only [Function.comp_def] at hu
    have he : Fin.cons (g 0) (fun i : Fin n ↦ g i.succ) = g := Fin.cons_self_tail g
    simp only [tabulate,ht,hu,Option.bind_eq_bind,Option.bind_some,he]
    rfl

def step (n : ℕ) (xs : Bits) : Option (Projection.System n × ℕ) := do
  let (⟨r,flags⟩,s) ← kinds n xs
  let (a,t) ← column true (some (Fin.last n)) r xs
  let (c,u) ← column false (some (Fin.last n)) r xs
  let (vs,v) ← tabulate n fun j ↦ col (some j.castSucc) xs flags a c
  let (rhs,w) ← col (n := n) none xs flags a c
  return (⟨r,Matrix.of fun i j ↦ vs j i,rhs⟩,s+(t+u)+v+w)

noncomputable def overhead (n x : ℕ) :=
  (tags n).fuel x + fee (some (Fin.last n)) x +
    (∑ j : Fin n, fee (some j.castSucc) x) + fee (n := n) none x

private theorem reorder (a b c d e f g : ℕ) :
    a+(b+c)+(d+e)+(f+g) ≤ e+g+(a+(b+c)+d+f) := by omega

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

theorem step_spec : ∃ t, step n (system A b) = some (Projection.step A b,t) ∧
    t ≤ ReducedTable.cost A b (Projection.rows A) + overhead n (system A b).length := by
  obtain ⟨s,hs,hs'⟩ := kinds_spec A b
  obtain ⟨t,ht,ht'⟩ := column_spec A b true (some (Fin.last n))
  obtain ⟨u,hu,hu'⟩ := column_spec A b false (some (Fin.last n))
  obtain ⟨v,hv,hv'⟩ := bounded (n := n) _ _ _ (fun j ↦ col_spec A b (some j.castSucc))
  obtain ⟨w,hw,hw'⟩ := col_spec A b none
  refine ⟨s+(t+u)+v+w,?_,?_⟩
  · unfold step
    refine feed hs ?_
    refine feed ht ?_
    refine feed hu ?_
    refine feed hv ?_
    refine feed hw ?_
    rfl
  · rw [Finset.sum_add_distrib] at hv'
    have h := Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add hs' (Nat.add_le_add ht' hu')) hv') hw'
    refine h.trans ?_
    simp only [overhead,fee,ReducedTable.cost,ProjectionRoute.value]
    exact reorder ((tags n).fuel _) (budget (program true (some (Fin.last n))) _)
      (budget (program false (some (Fin.last n))) _) _ _ _ _

end FlatnessBits.RoutedTable
