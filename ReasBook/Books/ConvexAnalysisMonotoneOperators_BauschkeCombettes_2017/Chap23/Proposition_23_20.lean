/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Definition_20_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Proposition_20_10
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap21.Theorem_21_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap23.Proposition_23_7
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap23.Proposition_23_22

open scoped Pointwise SetValuedOperator
open ERealFunction

universe u

namespace SetValuedOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Helper for Proposition 23.20: for any self-map `T`, the singleton-valued operator induced by
`T` plus its residual `x ↦ x - T x` is the identity operator. -/
private theorem toSetValuedOperator_add_residual_eq_id
    (T : H → H) :
    T.toSetValuedOperator + (fun x : H ↦ x - T x).toSetValuedOperator =
      id.toSetValuedOperator := by
  ext x y
  -- Both sides are singleton-valued, so the sum reduces to the explicit equality
  -- `T x + (x - T x) = x`.
  rw [Pi.add_apply, Function.toSetValuedOperator_apply, Set.mem_add,
    Function.toSetValuedOperator_apply]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    rw [Set.mem_singleton_iff] at hu hv
    subst u v
    simpa using huv.symm
  · intro hy
    have hyx : y = x := by
      simpa [Function.toSetValuedOperator_apply] using hy
    subst y
    refine ⟨T x, by simp, x - T x, by simp, ?_⟩
    abel_nf

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Helper for Proposition 23.20: subtracting the singleton-valued operator induced by `T` from
the identity operator gives the residual singleton-valued operator `x ↦ x - T x`. -/
private theorem id_sub_toSetValuedOperator_eq_residual
    (T : H → H) :
    id.toSetValuedOperator - T.toSetValuedOperator =
      (fun x : H ↦ x - T x).toSetValuedOperator := by
  ext x y
  -- Pointwise subtraction of singleton-valued operators is the explicit residual equality
  -- `x - T x`.
  rw [Pi.sub_apply, Function.toSetValuedOperator_apply, Set.mem_sub,
    Function.toSetValuedOperator_apply]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    rw [Set.mem_singleton_iff] at hu hv
    subst u v
    simpa using huv.symm
  · intro hy
    have hyx : y = x - T x := by
      simpa [Function.toSetValuedOperator_apply] using hy
    subst y
    refine ⟨x, by simp, T x, by simp, ?_⟩
    abel_nf

omit [CompleteSpace H] in
/-- Helper for Proposition 23.20: if a self-map `T` realizes `J[(γ : ℝ) • A]`, then the scaled
residual `x ↦ (γ : ℝ)⁻¹ • (x - T x)` realizes `{}^[γ] A`. -/
private theorem scaledResidual_toSetValuedOperator_eq_yosidaApproximation
    (A : SetValuedOperator H H) (γ : PosReal) (T : H → H)
    (hT : T.toSetValuedOperator = J[((γ : ℝ) • A)]) :
    (fun x : H ↦ (γ : ℝ)⁻¹ • (x - T x)).toSetValuedOperator = {}^[γ] A := by
  ext x y
  rw [Function.toSetValuedOperator_apply, yosidaApproximation_apply, ← hT,
    Function.toSetValuedOperator_apply]
  constructor
  · rw [Set.mem_singleton_iff]
    intro hy
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero γ.2.ne'), inv_inv, Set.mem_sub]
    refine ⟨x, by simp, T x, by simp, ?_⟩
    calc
      x - T x = (γ : ℝ) • ((γ : ℝ)⁻¹ • (x - T x)) := by
        simp [smul_smul, mul_inv_cancel₀ γ.2.ne']
      _ = (γ : ℝ) • y := by
        rw [hy]
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero γ.2.ne'), inv_inv, Set.mem_sub]
    rintro ⟨z, rfl, w, rfl, hzw⟩
    rw [Set.mem_singleton_iff]
    simpa [smul_smul, inv_mul_cancel₀ γ.2.ne'] using
      (congrArg (fun v : H ↦ (γ : ℝ)⁻¹ • v) hzw).symm

omit [CompleteSpace H] in
/-- Helper for Proposition 23.20: if a self-map `T` realizes `J[(γ : ℝ) • A]`, then the Yosida
value at `x` is the singleton containing the scaled residual `(γ : ℝ)⁻¹ • (x - T x)`. -/
private theorem yosidaApproximation_eq_singleton_scaledResidual_of_toSetValuedOperator_eq
    (A : SetValuedOperator H H) (γ : PosReal) (T : H → H)
    (hT : T.toSetValuedOperator = J[((γ : ℝ) • A)]) (x : H) :
    ({}^[γ] A) x = ({(γ : ℝ)⁻¹ • (x - T x)} : Set H) := by
  rw [← scaledResidual_toSetValuedOperator_eq_yosidaApproximation A γ T hT,
    Function.toSetValuedOperator_apply]

omit [CompleteSpace H] in
/-- Helper for Proposition 23.20: if a self-map `T` realizes `J[(γ : ℝ) • A]`, then the residual
`x ↦ x - T x` realizes `(γ : ℝ) • {}^[γ] A`. -/
private theorem residual_toSetValuedOperator_eq_smul_yosidaApproximation
    (A : SetValuedOperator H H) (γ : PosReal) (T : H → H)
    (hT : T.toSetValuedOperator = J[((γ : ℝ) • A)]) :
    (fun x : H ↦ x - T x).toSetValuedOperator = (γ : ℝ) • {}^[γ] A := by
  ext x y
  rw [Function.toSetValuedOperator_apply, Pi.smul_apply,
    yosidaApproximation_eq_singleton_scaledResidual_of_toSetValuedOperator_eq A γ T hT x]
  simp [smul_smul, γ.2.ne']

omit [CompleteSpace H] in
/-- Helper for Proposition 23.20: positive scalar multiples of a maximally monotone operator stay
maximally monotone. -/
private theorem maximal_isMonotone_smul
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) (γ : PosReal) :
    Maximal IsMonotone ((γ : ℝ) • A) := by
  rw [maximal_iff_mem_iff]
  intro x u
  rw [Pi.smul_apply, Set.mem_smul_set_iff_inv_smul_mem₀ γ.2.ne']
  constructor
  · intro hxu y v hv
    rw [Pi.smul_apply, Set.mem_smul_set_iff_inv_smul_mem₀ γ.2.ne'] at hv
    have hrel := (Maximal.mem_iff hA x ((γ : ℝ)⁻¹ • u)).1 hxu hv
    rw [← smul_sub, real_inner_smul_right] at hrel
    nlinarith [inv_pos.mpr γ.2]
  · intro hrel
    refine (Maximal.mem_iff hA x ((γ : ℝ)⁻¹ • u)).2 ?_
    intro y w hw
    have hw' : (γ : ℝ) • w ∈ ((γ : ℝ) • A) y := by
      simpa [Pi.smul_apply] using Set.smul_mem_smul_set hw
    have hrel' := hrel hw'
    have hrewrite :
        inner ℝ (x - y) (u - (γ : ℝ) • w) =
          (γ : ℝ) * inner ℝ (x - y) (((γ : ℝ)⁻¹ : ℝ) • u - w) := by
      calc
        inner ℝ (x - y) (u - (γ : ℝ) • w)
            = inner ℝ (x - y) ((γ : ℝ) • (((γ : ℝ)⁻¹ : ℝ) • u - w)) := by
                congr 2
                calc
                  u - (γ : ℝ) • w = (γ : ℝ) • (((γ : ℝ)⁻¹ : ℝ) • u) - (γ : ℝ) • w := by
                    rw [smul_inv_smul₀ γ.2.ne' u]
                  _ = (γ : ℝ) • ((((γ : ℝ)⁻¹ : ℝ) • u) - w) := by
                    rw [smul_sub]
        _ = (γ : ℝ) * inner ℝ (x - y) ((((γ : ℝ)⁻¹ : ℝ) • u) - w) := by
              rw [real_inner_smul_right]
    rw [hrewrite] at hrel'
    by_contra hneg
    have hneg' : inner ℝ (x - y) ((((γ : ℝ)⁻¹ : ℝ) • u) - w) < 0 := lt_of_not_ge hneg
    have hlt : (γ : ℝ) * inner ℝ (x - y) ((((γ : ℝ)⁻¹ : ℝ) • u) - w) < 0 := by
      exact mul_neg_of_pos_of_neg γ.2 hneg'
    linarith

/-- Helper for Proposition 23.20: the resolvent of `γ • A` is everywhere defined for maximally
monotone `A`. -/
private theorem dom_resolvent_smul_eq_univ_of_maximal
    (A : SetValuedOperator H H) (hA : Maximal IsMonotone A) (γ : PosReal) :
    (J[((γ : ℝ) • A)]).dom = Set.univ := by
  have hγAmax : Maximal IsMonotone (((γ : ℝ) • A) : SetValuedOperator H H) :=
    maximal_isMonotone_smul hA γ
  simpa [resolvent_def] using
    (maximal_iff_range_id_add_eq_univ (((γ : ℝ) • A) : SetValuedOperator H H)
      (Maximal.isMonotone hγAmax)).1 hγAmax

/-- Helper for Proposition 23.20: every resolvent fiber `J[(γ : ℝ) • A] x` is a singleton when
`A` is maximally monotone. -/
private theorem exists_eq_singleton_resolvent_smul_of_maximal
    (A : SetValuedOperator H H) (hA : Maximal IsMonotone A) (γ : PosReal) (x : H) :
    ∃ y : H, J[((γ : ℝ) • A)] x = ({y} : Set H) := by
  have hxdom : x ∈ (J[((γ : ℝ) • A)]).dom := by
    rw [dom_resolvent_smul_eq_univ_of_maximal A hA γ]
    simp
  rw [mem_dom_iff] at hxdom
  rcases hxdom with ⟨y, hy⟩
  exact ⟨y, resolvent_smul_eq_singleton_of_mem (Maximal.isMonotone hA) γ hy⟩

/-- Helper for Proposition 23.20: choose the unique resolvent value of `J[(γ : ℝ) • A] x`. -/
private noncomputable def resolventMap
    (A : SetValuedOperator H H) (hA : Maximal IsMonotone A) (γ : PosReal) : H → H :=
  fun x ↦ Classical.choose (exists_eq_singleton_resolvent_smul_of_maximal A hA γ x)

/-- Helper for Proposition 23.20: the chosen resolvent point realizes the singleton resolvent
fiber. -/
private theorem resolvent_smul_eq_singleton_resolventMap_of_maximal
    (A : SetValuedOperator H H) (hA : Maximal IsMonotone A) (γ : PosReal) (x : H) :
    J[((γ : ℝ) • A)] x = ({resolventMap A hA γ x} : Set H) :=
  Classical.choose_spec (exists_eq_singleton_resolvent_smul_of_maximal A hA γ x)

/-- Helper for Proposition 23.20: the chosen resolvent map realizes `J[(γ : ℝ) • A)]` as a
singleton-valued operator. -/
private theorem resolventMap_toSetValuedOperator_eq
    (A : SetValuedOperator H H) (hA : Maximal IsMonotone A) (γ : PosReal) :
    (resolventMap A hA γ).toSetValuedOperator = J[((γ : ℝ) • A)] := by
  ext x y
  rw [Function.toSetValuedOperator_apply,
    resolvent_smul_eq_singleton_resolventMap_of_maximal A hA γ x]

/-- Helper for Proposition 23.20: a maximally monotone operator satisfies the canonical
Yosida-owner identity `Id = J[γ • A] + γ • {}^[γ] A`. -/
private theorem id_eq_resolvent_smul_add_smul_yosidaApproximation_of_maximal
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) (γ : PosReal) :
    id.toSetValuedOperator = J[((γ : ℝ) • A)] + (γ : ℝ) • {}^[γ] A := by
  -- Move to the singleton-valued resolvent realizer and identify the scaled residual
  -- with the canonical Yosida owner.
  let T := resolventMap A hA γ
  calc
    id.toSetValuedOperator =
        T.toSetValuedOperator + (fun x : H ↦ x - T x).toSetValuedOperator := by
          simpa [T] using (toSetValuedOperator_add_residual_eq_id T).symm
    _ = J[((γ : ℝ) • A)] + (fun x : H ↦ x - T x).toSetValuedOperator := by
          rw [resolventMap_toSetValuedOperator_eq A hA γ]
    _ = J[((γ : ℝ) • A)] + (γ : ℝ) • {}^[γ] A := by
          rw [residual_toSetValuedOperator_eq_smul_yosidaApproximation A γ T
            (resolventMap_toSetValuedOperator_eq A hA γ)]

/-- Proposition 23.20 / equation (23.16): if `A : H → 2^H` is maximally monotone and
`γ ∈ ℝ_{++}`, then
`Id = J_{γ A} + γ J_{γ⁻¹ A⁻¹} ∘ (γ⁻¹ Id)`. -/
theorem id_eq_resolvent_smul_add_resolvent_inverse_comp
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) (γ : PosReal) :
    id.toSetValuedOperator =
      J[((γ : ℝ) • A)] +
        (γ : ℝ) •
          (J[(((γ : ℝ)⁻¹) • A⁻¹)]).comp (((γ : ℝ)⁻¹) • id.toSetValuedOperator) := by
  -- Prove the canonical Yosida-owner identity first, then rewrite the
  -- Yosida term with Proposition 23.7(ii).
  calc
    id.toSetValuedOperator = J[((γ : ℝ) • A)] + (γ : ℝ) • {}^[γ] A := by
      exact id_eq_resolvent_smul_add_smul_yosidaApproximation_of_maximal hA γ
    _ =
        J[((γ : ℝ) • A)] +
          (γ : ℝ) •
            (J[(((γ : ℝ)⁻¹) • A⁻¹)]).comp (((γ : ℝ)⁻¹) • id.toSetValuedOperator) := by
          rw [yosidaApproximation_eq_resolvent_inverse_comp_inv_smul_id]

/-- In particular, for maximally monotone `A : H → 2^H`, the resolvent of the inverse operator is
`Id - J[A]`. This is equation `(23.17)` in the source. -/
theorem resolvent_inverse_eq_id_sub_resolvent
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) :
    J[A⁻¹] = id.toSetValuedOperator - J[A] := by
  -- Express the inverse resolvent as the unscaled Yosida approximation, then rewrite
  -- the residual through the canonical resolvent realizer.
  calc
    J[A⁻¹] = {}^[(1 : PosReal)] A := by
      symm
      rw [yosidaApproximation_eq_inverse_smul_id_add_inverse]
      simp [resolvent_def]
    _ = (1 : ℝ) • {}^[(1 : PosReal)] A := by
      simp
    _ =
        (fun x : H ↦ x - resolventMap A hA (1 : PosReal) x).toSetValuedOperator := by
          symm
          exact
            residual_toSetValuedOperator_eq_smul_yosidaApproximation A (1 : PosReal)
              (resolventMap A hA (1 : PosReal))
              (resolventMap_toSetValuedOperator_eq A hA (1 : PosReal))
    _ = id.toSetValuedOperator - (resolventMap A hA (1 : PosReal)).toSetValuedOperator := by
          symm
          exact id_sub_toSetValuedOperator_eq_residual (resolventMap A hA (1 : PosReal))
    _ = id.toSetValuedOperator - J[A] := by
          simpa using
            congrArg
              (fun B : SetValuedOperator H H ↦ id.toSetValuedOperator - B)
              (resolventMap_toSetValuedOperator_eq A hA (1 : PosReal))

/-- Companion bridge: the Yosida formulation of the preceding identity, obtained from
`id_eq_resolvent_smul_add_resolvent_inverse_comp` using Proposition 23.7. -/
theorem id_toSetValuedOperator_eq_resolvent_smul_add_smul_yosidaApproximation
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) (γ : PosReal) :
    id.toSetValuedOperator = J[((γ : ℝ) • A)] + (γ : ℝ) • {}^[γ] A := by
  -- This is exactly the canonical helper established before rewriting to the inverse-resolvent
  -- surface.
  exact id_eq_resolvent_smul_add_smul_yosidaApproximation_of_maximal hA γ

section

omit [CompleteSpace H]

/-- Consequence of Proposition 23.7 in the unscaled case `γ = 1`: the Yosida approximation of a
maximally monotone operator agrees with the resolvent of the inverse operator. -/
theorem yosidaApproximation_one_eq_resolvent_inverse
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) :
    {}^[(1 : PosReal)] A = J[A⁻¹] := by
  -- At `γ = 1`, Proposition 23.7(ii) collapses the Yosida owner to the resolvent of `A⁻¹`.
  let _ := hA
  rw [yosidaApproximation_eq_inverse_smul_id_add_inverse]
  simp [resolvent_def]

end

end SetValuedOperator
