/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoutedTable

/-! Polynomial bound for the executed routing, parsing and rational arithmetic
subtotals along all eliminations at a fixed input dimension. -/
namespace FlatnessBits.RoutedTable
open Polynomial RoutedValues

theorem fee_poly {n : ℕ} (j : Option (Fin (n + 1))) :
    ∃ p : Polynomial ℕ, ∀ x, p.eval x = fee j x := by
  obtain ⟨p,hp⟩ := polynomial (program true j)
  obtain ⟨q,hq⟩ := polynomial (program false j)
  exact ⟨p+q,fun x ↦ by rw [eval_add,hp,hq,fee]⟩

private theorem total_poly {d : ℕ} (f : Fin d → ℕ → ℕ)
    (h : ∀ i, ∃ p : Polynomial ℕ, ∀ x, p.eval x = f i x) :
    ∃ p : Polynomial ℕ, ∀ x, p.eval x = ∑ i, f i x := by
  induction d with
  | zero => exact ⟨0,fun _ ↦ by simp⟩
  | succ d ih =>
    obtain ⟨p,hp⟩ := h 0
    obtain ⟨q,hq⟩ := ih (fun i ↦ f i.succ) (fun i ↦ h i.succ)
    exact ⟨p+q,fun x ↦ by rw [eval_add,hp,hq,Fin.sum_univ_succ]⟩

theorem overhead_poly (n : ℕ) : ∃ p : Polynomial ℕ, ∀ x, p.eval x = overhead n x := by
  obtain ⟨r,hr⟩ := (tags n).polynomial
  obtain ⟨p,hp⟩ := fee_poly (some (Fin.last n))
  obtain ⟨q,hq⟩ := total_poly (fun j : Fin n ↦ fee (some j.castSucc))
    (fun j ↦ fee_poly (some j.castSucc))
  obtain ⟨s,hs⟩ := fee_poly (n := n) none
  exact ⟨r+p+q+s,fun x ↦ by simp only [eval_add,hr,hp,hq,hs,overhead]⟩

def first : {n : ℕ} → Projection.System (n + 1) → Option (Projection.System 1 × ℕ)
  | 0,s => some (s,0)
  | n+1,s => do
    let (z,t) ← step (n+1) (system s.A s.b)
    let (v,u) ← first z
    return (v,t+u)

noncomputable def extra : {n : ℕ} → Projection.System (n + 1) → ℕ
  | 0,_ => 0
  | n+1,s => overhead (n+1) (system s.A s.b).length + extra (Projection.step s.A s.b)

theorem first_spec {n : ℕ} (s : Projection.System (n + 1)) :
    ∃ t, first s = some (Projection.first s,t) ∧ t ≤ ReducedProjection.cost s + extra s := by
  induction n with
  | zero => exact ⟨0,rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨t,ht,hb⟩ := step_spec s.A s.b
    obtain ⟨u,hu,hc⟩ := ih (Projection.step s.A s.b)
    refine ⟨t+u,by simp [first,ht,hu,Projection.first],?_⟩
    rw [ReducedProjection.cost,ReducedProjection.stepCost,extra]
    omega

theorem extra_bound (n : ℕ) (r k : Polynomial ℕ) :
    ∃ p : Polynomial ℕ, ∀ (x : ℕ) (s : Projection.System (n + 1)),
      s.m ≤ r.eval x → Projection.Fits s (k.eval x) → extra s ≤ p.eval x := by
  induction n generalizing r k with
  | zero =>
    refine ⟨0,fun x s _ _ ↦ ?_⟩
    simp [extra]
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih (r*r+r) (8*(k+1)+1)
    obtain ⟨q,hq⟩ := overhead_poly (n+1)
    refine ⟨q.comp (5*(r*(C (n+2)*k+k))+C (2*(n+2).size+2))+p,?_⟩
    intro x s hr hk
    have hr' := (Projection.row_count s.A).trans (Nat.add_le_add (Nat.mul_le_mul hr hr) hr)
    have ht := hp x (Projection.step s.A s.b)
      (by simpa only [eval_add,eval_mul] using hr')
      (by simpa only [eval_add,eval_mul,eval_ofNat,eval_one] using ProjectionEntry.next s _ hk)
    rw [extra,eval_add]
    refine Nat.add_le_add ?_ ht
    rw [← hq,eval_comp]
    apply evalMono
    simp only [eval_add,eval_mul,eval_ofNat,eval_C]
    have ha := (FlagProjection.fitted s _ hk).trans (Nat.mul_le_mul_right _ hr)
    have hl := (size_bounds s.A s.b).2
    exact hl.trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ha) _)

theorem first_bound (n : ℕ) (r k : Polynomial ℕ) :
    ∃ p : Polynomial ℕ, ∀ (x : ℕ) (s : Projection.System (n + 1)),
      s.m ≤ r.eval x → Projection.Fits s (k.eval x) →
      ∃ t w, first s = some (Projection.first s,t) ∧ Projection.Fits (Projection.first s) w ∧
        t + ProjectionPolynomial.terminal (Projection.first s) w ≤ p.eval x := by
  obtain ⟨p,hp⟩ := extra_bound n r k
  refine ⟨ReductionBudget.transform (ProjectionPolynomial.envelope n r k)+p,?_⟩
  intro x s hr hk
  obtain ⟨t,ht,hc⟩ := first_spec s
  obtain ⟨w,hw,hb⟩ := ProjectionPolynomial.bound s x r k hr hk
  have hu := ReductionBudget.transfer (ReducedProjection.covers s) hb
  have he := hp x s hr hk
  refine ⟨t,w,ht,hw,?_⟩
  rw [eval_add]
  omega

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ)

def project := first (WordProjection.graph A b d)

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ) (c : Fin n → ℤ),
    ∃ t w, project U v c = some (Projection.project U v c,t) ∧
      Projection.Fits (Projection.project U v c) w ∧
      t + ProjectionPolynomial.terminal (Projection.project U v c) w ≤
        p.eval (ProjectionPolynomial.size U v c) := by
  obtain ⟨p,hp⟩ := first_bound n (X+2) (X+3)
  refine ⟨p,?_⟩
  intro m U v c
  apply hp (ProjectionPolynomial.size U v c) (WordProjection.graph U v c)
  · simp only [WordProjection.graph,eval_add,eval_X,eval_ofNat,ProjectionPolynomial.size,
      rational_linear_system_encoding_size]
    have := vector_size_ge v
    omega
  · simp only [eval_add,eval_X,eval_ofNat]
    exact Projection.graph_fits U v c

theorem values (z : Projection.System 1) (t : ℕ) (h : project A b d = some (z, t)) :
    Projection.values z = integral_direction_linear_form d '' rational_matrix_polyhedron A b := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨u,_,hu,_⟩ := hp A b d
  rw [hu,Option.some.injEq,Prod.mk.injEq] at h
  rw [← h.1,Projection.project_spec]

end FlatnessBits.RoutedTable
