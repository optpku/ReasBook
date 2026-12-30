/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SerializedProjection
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowComparison
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowWalk
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_GraphGuard
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_GraphConsume

/-! Read the addressed row on the bit machine. A zero row terminates
early. Otherwise emit its complete graph and consume those bits in the
first elimination. The table-based path below is a cost reference. -/
namespace FlatnessBits.RoutedFixed
open Polynomial RowComparison RowAccess
variable {m n : ℕ}

abbrev singleton {d : ℕ} (s : Projection.System (d + 1)) := GraphConsume.viaTable s

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

theorem singleton_bound (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ) (i : Fin m), ∃ t,
    singleton (RowGraph.graph U v i) = some (SingletonEnds.same (RowGraph.extrema U v i),t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨p,hp⟩ := SerializedProjection.first_bound n (X+2) (X+3)
  let k : Polynomial ℕ := 2*(C (4^n)*(X+3+1))+1
  refine ⟨p+(ReductionBudget.transform p+(1000*k+1000)),?_⟩
  intro m U v i
  let x := rational_linear_system_encoding_size U v
  let s := RowGraph.graph U v i
  have h₁ : s.m ≤ (X+2 : Polynomial ℕ).eval x := by
    rw [eval_add,eval_X,eval_ofNat]
    exact Nat.add_le_add_right (rows_le U v) 2
  have h₂ : Projection.Fits s ((X+3 : Polynomial ℕ).eval x) := by
    rw [eval_add,eval_X,eval_ofNat]
    exact RowGraph.fits U v i
  obtain ⟨t,w,ht,hw,hb⟩ := hp x s h₁ h₂
  have he : WordEndpoints.cost (Projection.first s) ≤ p.eval x :=
    (WordEndpoints.bound _ w hw).trans ((Nat.le_add_left _ _).trans hb)
  have hu := ReductionBudget.bounded (ReducedEndpoints.covers _) he
  have hk : Projection.Fits (Projection.first s) (k.eval x) := by
    simp only [k,eval_add,eval_mul,eval_ofNat,eval_C,eval_X,eval_one]
    exact row_width U v i
  obtain ⟨u,hr,hc⟩ := terminal _ _ hk
  refine ⟨t+u,?_,?_⟩
  · change singleton s = _
    rw [singleton,GraphConsume.viaTable,ht]
    simp only [Option.bind_eq_bind,Option.bind_some,hr]
    rfl
  · rw [eval_add,eval_add,eval_add,eval_mul,eval_ofNat]
    exact Nat.add_le_add ((Nat.le_add_right _ _).trans hb)
      (hc.trans (Nat.add_le_add_right hu _))

theorem project_bound (n : ℕ) : ∃ q : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ) (i : Fin m), ∃ t,
    GraphConsume.check n (GraphBits.encoded U v i) =
      some (SingletonEnds.same (RowGraph.extrema U v i),t) ∧
      t ≤ q.eval (system U v).length := by
  obtain ⟨q,hq⟩ := singleton_bound (n+1)
  refine ⟨q,?_⟩
  intro m U v i
  obtain ⟨u,hu,hc⟩ := hq U v i
  obtain ⟨a,w,_,hw,he⟩ := GraphConsume.saved (RowGraph.graph U v i) hu
  exact ⟨w,hw,(show w ≤ u by rw [he]; exact Nat.le_add_left _ _).trans
    (hc.trans (evalMono _ (size_bounds U v).1))⟩

def inspect (n : ℕ) (ys : Bits) (t : ℕ) : Option (Bool × ℕ) := do
  if ys.isEmpty then return (false,t)
  else
    let (eq,u) ← GraphConsume.check (n-1) ys
    return (eq,t+u)

def testBits (n : ℕ) (xs : Bits) : Option (Bool × ℕ) := do
  let (ys,t) ← IndexedCode.compute (GraphGuard.routine n) xs
  inspect n ys t

/-- Compatibility with existing scan callers. Only the dimension and
the actual input bits enter the executable test. -/
def test (_A : Matrix (Fin m) (Fin n) ℚ) (_b : Fin m → ℚ) := testBits n

private theorem consume {n : ℕ} {ys : Bits} {t u : ℕ} {eq : Bool}
    (hy : ys.isEmpty = false) (h : GraphConsume.check n ys = some (eq, u)) :
    inspect (n+1) ys t = some (eq,t+u) := by
  rw [inspect,hy,if_neg (by decide : ¬ false = true)]
  refine feed h ?_
  rfl

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ) (i : Fin m), ∃ t,
    test U v (indexed i.val (system U v)) = some (WordRows.flag U v i,t) ∧
      t ≤ p.eval (system U v).length := by
  obtain ⟨p,hp⟩ := GraphGuard.measured n
  obtain ⟨q,hq⟩ := project_bound (n-1)
  refine ⟨p+q,?_⟩
  intro m U v i
  obtain ⟨t,ht,hb⟩ := hp U v i
  rw [eval_add,WordRows.flag,← combine,test,testBits]
  by_cases hz : U i = 0
  · rw [decide_eq_false (not_not.mpr hz),Bool.false_and]
    refine ⟨t,feed ht ?_,hb.trans (Nat.le_add_right _ _)⟩
    rw [GraphGuard.output,if_pos hz]
    rfl
  · rw [decide_eq_true hz,Bool.true_and]
    cases n with
    | zero => exact False.elim (hz (Subsingleton.elim _ _))
    | succ n =>
      obtain ⟨u,hu,hc⟩ := hq U v i
      refine ⟨t+u,feed ht ?_,Nat.add_le_add hb hc⟩
      rw [GraphGuard.output,if_neg hz]
      exact consume (GraphGuard.nonempty U v i) hu

end FlatnessBits.RoutedFixed
