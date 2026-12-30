/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoutedBounded
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoutedExtrema
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedDomain

/-! Boundedness, emptiness and full dimension using the routed columns
for coordinate boundedness and the zero direction. Short circuits preserve the exact decision and charge
only invoked subroutines. The bound is for their instruction subtotal. -/
namespace FlatnessBits.RoutedDomain
open Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def check : Option (Bool × ℕ) := do
  let (bounded,t) ← RoutedBounded.check A b
  if !bounded then return (false,t)
  let (zero,u) ← RoutedExtrema.run A b 0
  if zero.isNone then return (false,t+u)
  let (ok,v) ← ReducedDomain.noFixed A b
  return (ok,t+u+v)

theorem account {t u : ℕ}
    (ht : RoutedBounded.check A b = some (BoundedTest.check A b, t))
    (hu : RoutedExtrema.run A b 0 = some (Projection.extrema A b 0, u)) :
    ∃ w, check A b = some (DomainTest.check A b,w) ∧ w ≤ t+u+ReducedDomain.cost A b := by
  cases hb : BoundedTest.check A b with
  | false =>
    refine ⟨t,by simp [check,ht,hb,DomainTest.check],by omega⟩
  | true =>
    have hc := BoundedTest.sound A b hb
    cases he : Projection.extrema A b 0 with
    | none => exact ⟨t+u,by simp [check,ht,hb,hu,he,DomainTest.check],Nat.le_add_right _ _⟩
    | some pair =>
      have hne : (rational_matrix_polyhedron A b).Nonempty := by
        by_contra hem
        have hx := (Projection.extrema_none A b 0 hc).mpr (Set.not_nonempty_iff_eq_empty.mp hem)
        rw [he] at hx
        contradiction
      refine ⟨t+u+ReducedDomain.rowCost A b,?_,?_⟩
      · simp [check,ht,hb,hu,he,ReducedDomain.rows_spec A b hc hne,DomainTest.check]
      · simp only [ReducedDomain.cost,hb,he,if_true,Option.isNone_some,Bool.false_eq_true,if_false]
        omega

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ), ∃ t,
    check U v = some (DomainTest.check U v,t) ∧ t ≤ p.eval (system U v).length := by
  obtain ⟨p,hp⟩ := RoutedBounded.certified n
  obtain ⟨q,hq⟩ := RoutedExtrema.certified n
  obtain ⟨r,hr⟩ := ReducedDomain.polynomial n
  refine ⟨p+q.comp (X+C (EncodingSize.integerVector (0 : Fin n → ℤ)))+r,?_⟩
  intro m U v
  obtain ⟨t,ht,hb⟩ := hp U v
  obtain ⟨u,hu,hc⟩ := hq U v 0
  obtain ⟨w,hw,he⟩ := account U v ht hu
  refine ⟨w,hw,he.trans ?_⟩
  rw [eval_add]
  refine Nat.add_le_add (le_trans ?_ (evalMono (p+q.comp (X+C
    (EncodingSize.integerVector (0 : Fin n → ℤ)))) (size_bounds U v).1)) (hr U v)
  rw [eval_add,eval_comp,eval_add,eval_X,eval_C]
  exact Nat.add_le_add hb hc

theorem specification : (∃ t, check A b = some (true,t)) ↔
    (interior (rational_matrix_polyhedron A b)).Nonempty ∧
      IsCompact (rational_matrix_polyhedron A b) := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨t,ht,_⟩ := hp A b
  rw [ht,← DomainTest.check_iff]
  simp

end FlatnessBits.RoutedDomain
