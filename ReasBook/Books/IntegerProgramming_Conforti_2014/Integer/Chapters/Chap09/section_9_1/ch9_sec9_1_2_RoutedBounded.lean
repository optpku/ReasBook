/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoutedBudget
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FlagBounded

/-! Execute the routed projection and the two-sided interval test for
every coordinate, using the original coordinate directions. -/
namespace FlatnessBits.RoutedBounded
open Polynomial ProjectionPolynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def coord (j : Fin n) : Option (Bool × ℕ) :=
  FlagBounded.useTest FlagInterval.test (RoutedTable.project A b (Pi.single j 1))

def check : Option (Bool × ℕ) := do
  let (flags,t) ← FractionValue.tabulate n (coord A b)
  return (decide (∀ j, flags j = true),t)

theorem aggregate (k : ℕ) (h : ∀ j, ∃ t,
    coord A b j = some (BoundedTest.twoSided (BoundedTest.coord A b j), t) ∧ t ≤ k) :
    ∃ t, check A b = some (BoundedTest.check A b,t) ∧ t ≤ n*k := by
  obtain ⟨t,ht,hb⟩ := FlagBounded.table k (coord A b)
    (fun j ↦ BoundedTest.twoSided (BoundedTest.coord A b j)) h
  refine ⟨t,?_,hb⟩
  simp only [check,ht,Option.bind_eq_bind,Option.bind_some,Option.pure_def,BoundedTest.check]

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ),
    ∃ t, check U v = some (BoundedTest.check U v,t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨r,hr⟩ := RoutedTable.certified n
  obtain ⟨q,hq⟩ := FlagBounded.terminal_test
  let g := r.comp (X+C (n*2))
  refine ⟨C n*(g+q.comp (5*g+4)),?_⟩
  intro m U v
  let x := rational_linear_system_encoding_size U v
  rw [eval_mul,eval_C]
  apply aggregate
  intro j
  obtain ⟨t,w,ht,hw,hb⟩ := hr U v (Pi.single j 1)
  obtain ⟨u,hu,he⟩ := hq (Projection.project U v (Pi.single j 1))
  refine ⟨t+u,?_,?_⟩
  · unfold coord BoundedTest.coord
    exact FlagBounded.useTest_spec FlagInterval.test _ _ t u ht hu
  have hi : t + terminal (Projection.project U v (Pi.single j 1)) w ≤ g.eval x := by
    unfold g
    rw [eval_comp,eval_add,eval_X,eval_C]
    exact hb.trans (evalMono _ (Nat.add_le_add_left (WordBounded.single_size j) _))
  have hs := FlagBounded.serialized _ w hw
  have hf : u ≤ q.eval (5*g.eval x+4) :=
    he.trans (evalMono q (hs.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 5 ((Nat.le_add_left _ _).trans hi)) 4)))
  rw [FlagBounded.nested]
  exact Nat.add_le_add ((Nat.le_add_right _ _).trans hi) hf

theorem sound {t : ℕ} (h : check A b = some (true, t)) :
    IsCompact (rational_matrix_polyhedron A b) := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨_,ht,_⟩ := hp A b
  rw [ht,Option.some.injEq,Prod.mk.injEq] at h
  exact BoundedTest.sound A b h.1

end FlatnessBits.RoutedBounded
