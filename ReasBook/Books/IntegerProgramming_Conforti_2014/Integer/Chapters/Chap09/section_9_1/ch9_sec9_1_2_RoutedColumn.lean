/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoutedValues
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IndexedCode

/-! Decode normalized operands from actual output words. The polynomial
bounds instruction subtotals only, including the normalization programs. -/
namespace FlatnessBits.RoutedValues
open Polynomial ProjectionRoute
variable {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def compute (p : BitRoutine) (xs : Bits) := run p.code xs (p.fuel xs.length)

/-- Index only the instruction table. The interpreter result, including
the instruction count and any failure, is unchanged on all inputs. -/
@[csimp] theorem compute_indexed : @compute = @IndexedCode.compute := by
  funext p xs
  exact (IndexedCode.exact_run p.code xs (p.fuel xs.length)).symm

def column (l : Bool) (j : Option (Fin (n + 1))) (k : ℕ) (xs : Bits) :
    Option ((Fin k → ℚ) × ℕ) := do
  let (ys,t) ← compute (program l j) xs
  let (v,[],u) ← ReadSystem.many ReducedInput.fraction k ys | none
  return (v,t+u)

def operands (l : Bool) (j : Option (Fin (n + 1))) (i : Fin (Projection.rows A).length) :=
  value A b j (side l ((Projection.rows A).get i))

noncomputable def budget (p : BitRoutine) (x : ℕ) :=
  p.fuel x + p.fuel x * ReducedInput.limit.eval (p.fuel x)

theorem polynomial (p : BitRoutine) : ∃ q : Polynomial ℕ, ∀ x, q.eval x = budget p x := by
  obtain ⟨q,hq⟩ := p.polynomial
  exact ⟨q+q*ReducedInput.limit.comp q,fun x ↦ by rw [eval_add,eval_mul,eval_comp,hq,budget]⟩

theorem column_spec (l : Bool) (j : Option (Fin (n + 1))) : ∃ t,
    column l j (Projection.rows A).length (system A b) = some (operands A b l j,t) ∧
    t ≤ budget (program l j) (system A b).length := by
  have hr : PolyReader.Reads ReducedInput.fraction rational ReducedInput.limit := by
    intro q tail
    obtain ⟨t,ht,hb⟩ := ReducedInput.polynomial q tail
    exact ⟨t,ht,hb.trans (Nat.le_mul_of_pos_left _ (by rw [rational_length]; omega))⟩
  have he : List.ofFn (operands A b l j) = values A b l j := by
    change List.ofFn ((value A b j ∘ side l) ∘ (Projection.rows A).get) = _
    rw [← List.map_ofFn,List.ofFn_get]
    rfl
  obtain ⟨t,ht,hl,hc⟩ := BitRoutine.measured (encode A b l j)
  obtain ⟨u,hu,hb⟩ := PolyReader.many_spec hr _ (operands A b l j) []
  simp only [he,List.append_nil] at hu hb
  refine ⟨t+u,?_,Nat.add_le_add hc (hb.trans (Nat.mul_le_mul
    (hl.le.trans hc) (evalMono _ (hl.le.trans hc))))⟩
  simp only [column,compute,ht,Option.bind_eq_bind,Option.bind_some,hu]
  rfl

def kinds (n : ℕ) (xs : Bits) : Option ((Σ k, Fin k → Bool) × ℕ) := do
  let (ys,t) ← compute (tags n) xs
  return (⟨ys.length,ys.get⟩,t)

theorem kinds_spec : ∃ t, kinds n (system A b) =
    some (⟨(Projection.rows A).length,Sum.isLeft ∘ (Projection.rows A).get⟩,t) ∧
    t ≤ (tags n).fuel (system A b).length := by
  obtain ⟨t,ht,_,hb⟩ := BitRoutine.measured (tag_spec A b)
  refine ⟨t,?_,hb⟩
  have aux (rs : List (Projection.Index m)) :
      (⟨(rs.map Sum.isLeft).length,(rs.map Sum.isLeft).get⟩ : Σ k, Fin k → Bool) =
        ⟨rs.length,Sum.isLeft ∘ rs.get⟩ := by
    refine Sigma.ext (List.length_map _) ?_
    have val_eq {a b : ℕ} (i : Fin a) (j : Fin b) (e : a = b) (h : HEq i j) :
        i.val = j.val := by
      subst b
      rw [eq_of_heq h]
    apply Function.hfunext
    · exact congrArg Fin (List.length_map _)
    intro i j hij
    have e := val_eq i j (List.length_map _) hij
    apply heq_of_eq
    simp [e]
  simp only [kinds,compute,ht,Option.bind_eq_bind,Option.bind_some,aux,Option.pure_def]

end FlatnessBits.RoutedValues
