/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Exact.Initialization

/-! Theorem 7.22. Eventual correctness for any genuine covering ellipsoid,
and one uniform polynomial for the explicit initialization and test budget. -/
noncomputable section
namespace Exact722
open EllipsoidCut EllipsoidCut.Grid MeasureTheory EncodingSize Filter
open scoped Matrix
variable {n m : ℕ}

lemma Body.compact (E : Body n) : IsCompact E.carrier := by
  let f := fun y => E.A⁻¹ *ᵥ y + E.center
  have hf : Continuous f := by unfold f Matrix.mulVec dotProduct; fun_prop
  have hc : IsClosed E.carrier := by
    apply isClosed_le _ continuous_const
    simp only [Body.eval, Matrix.mulVec, dotProduct, Pi.add_apply]
    fun_prop
  refine ((isCompact_Icc (a:=fun _ : Fin n => (-1:ℝ)) (b:=fun _ => 1)).image hf).of_isClosed_subset hc ?_
  intro x hx
  exact ⟨E.eval x,⟨fun j => (abs_le.mp (coord hx j)).1,fun j => (abs_le.mp (coord hx j)).2⟩,
    by unfold f; rw [E.undo,sub_add_cancel]⟩

theorem eventually_correct {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (E : Body n) (he : rational_matrix_polyhedron A b ⊆ E.carrier) :
    ∃ t : ℕ, ∀ k ≥ t, ∀ p : Policy A b, (run p k E).1.IsCorrect A b ∧ (run p k E).2 ≤ k := by
  by_cases h : (interior (rational_matrix_polyhedron A b)).Nonempty
  · have hp : 0 < volume (rational_matrix_polyhedron A b) :=
      (isOpen_interior.measure_pos volume h).trans_le (measure_mono interior_subset)
    have hr : ENNReal.ofReal (ratio n) < 1 :=
      ENNReal.ofReal_lt_one.mpr (inv_lt_one_of_one_lt₀
        (by linarith [(step_bounds n).1] : 1 < 1+stepSize n/2))
    have ht := ENNReal.Tendsto.mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
      (Or.inr (E.compact.measure_lt_top (μ:=volume)).ne) tendsto_const_nhds (Or.inr (by simp))
    rw [zero_mul] at ht
    obtain ⟨t,ht'⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hp))
    exact ⟨t,fun k hk p => correct p k E (Set.Subset.refl _) he fun _ => ⟨h,ht' k hk⟩⟩
  · exact ⟨1,fun k _ p => correct p k E (Set.Subset.refl _) he fun hi => (h hi).elim⟩

namespace Input
variable (i : Input) (c : Parameters)
def delta : ℚ := 2^upper i.n (i.B c)
def epsilon : ℚ := (2^lower i.n (i.r c))⁻¹
def radius : ℚ := 2^i.B c
def solve := run (chooseStep i.A i.b) (i.tests c) (start i.n (i.B c))

structure Guarantee (π : Polynomial ℕ) : Prop where
  covers : Bornology.IsBounded i.P → IsValidEllipsoidInitialization i.A i.b (start i.n (i.B c)).state
  positive : 0 < i.delta c ∧ 0 < i.epsilon c ∧ 0 < i.radius c
  initial : volume (start i.n (i.B c)).carrier ≤ ENNReal.ofReal (i.delta c)
  full : (interior i.P).Nonempty → ENNReal.ofReal (i.epsilon c) ≤ volume i.P
  count_pos : 0 < i.tests c
  strict : ENNReal.ofReal (ratio i.n) ^ i.tests c * ENNReal.ofReal (i.delta c) <
    ENNReal.ofReal (i.epsilon c)
  allChoices : ∀ k ≥ i.tests c, ∀ p : Policy i.A i.b,
    (run p k (start i.n (i.B c))).1.IsCorrect i.A i.b ∧
    (run p k (start i.n (i.B c))).2 ≤ k
  output : (i.solve c).1.IsCorrect i.A i.b ∧ (i.solve c).2 ≤ i.tests c
  uniform : i.tests c + rational (i.delta c) + rational (i.epsilon c) + rational (i.radius c)
    ≤ π.eval i.size

end Input

/-- Constants and polynomial precede all dimensions and systems. The size
parameter is dimension plus maximum coefficient length, including the RHS. -/
theorem theorem722 :
    ∃ c : Input.Parameters, ∃ π : Polynomial ℕ, ∀ i : Input, i.Guarantee c π := by
  obtain ⟨c,hc⟩ := Input.prepare
  obtain ⟨π,hπ⟩ := Input.costs c
  refine ⟨c,π,fun i => ?_⟩
  have h := hc i
  have hsub : Truncate.region i.P (i.box c) ⊆ i.P := fun _ hx => hx.1
  have g (k : ℕ) (hk : i.tests c ≤ k) (p : Policy i.A i.b) :=
    from_ball p hsub h.outerBox h.innerBox hk
  refine ⟨h.bounded,?_,?_,?_,budget_pos _ _ _,?_,g,g _ le_rfl (chooseStep _ _),?_⟩
  · unfold Input.delta Input.epsilon Input.radius
    exact ⟨by positivity,by positivity,by positivity⟩
  · simpa [Input.delta] using initial_volume i.n (i.B c)
  · intro hi
    obtain ⟨_,z,hz⟩ := h.innerBox hi
    simpa [Input.epsilon] using (inner_volume z (i.r c)).trans (measure_mono (hz.trans hsub))
  · simpa [Input.delta,Input.epsilon,Input.tests] using dyadic_gap i.n (i.B c) (i.r c)
  · exact le_trans (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add le_rfl (width _).1) (width _).2) (width _).1) (hπ i)

theorem polynomial_iterations :
    ∃ c : Input.Parameters, ∃ π : Polynomial ℕ, ∀ (m n : ℕ)
      (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      let i : Input := ⟨m,n,A,b⟩
      (i.solve c).1.IsCorrect A b ∧ (i.solve c).2 ≤ i.tests c ∧
      i.tests c ≤ π.eval (n + UniformEllipsoidAlgorithm.rational_linear_system_encoding_size A b) := by
  obtain ⟨c,π,h⟩ := theorem722
  refine ⟨c,π,fun m n A b => ?_⟩
  let i : Input := ⟨m,n,A,b⟩
  have hi := h i
  refine ⟨hi.output.1,hi.output.2,?_⟩
  have := hi.uniform
  exact le_trans (by omega : i.tests c ≤ π.eval i.size)
    (poly_mono π (Nat.add_le_add_left i.bounds.2.2 _))

end Exact722
