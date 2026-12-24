/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Definition_9_12
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap11.Definition_11_11
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Definition_12_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Proposition_12_14
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap18.Proposition_18_7

universe u

namespace ERealFunction

section DifferentiabilityOfInfimalConvolutions

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation:70 f " □ₑ " g =>
  ERealFunction.infimalConvolution (fun z ↦ (f z : EReal)) (fun z ↦ (g z : EReal))

/-- The finite real representative of an `Ioi (⊥ : EReal)`-valued function. -/
abbrev toRealRepresentative (f : H → Set.Ioi (⊥ : EReal)) : H → ℝ :=
  fun x ↦ (f x : EReal).toReal

/-- The finite real representative of the infimal convolution `f □ g`. -/
noncomputable abbrev infimalConvolutionToReal
    (f g : H → Set.Ioi (⊥ : EReal)) : H → ℝ :=
  fun x ↦ ((f □ₑ g) x).toReal

-- Proof sketch: Proposition 12.14 gives that the infimal convolution is exact under the
-- supercoercive hypothesis and that the raw infimal convolution `f □ g` is proper and lies in
-- `Γ(H)`. Since `f` is finite everywhere, Proposition 12.6(ii) makes the effective domain of
-- `f □ g` all of `H`, so every `x : H` admits a minimizer `y` with
-- `(f □ g) x = f y + g (x - y)`. Apply the Fréchet conclusion of Proposition 18.7
-- pointwise, using the Fréchet differentiability of `f` at `y`, and conclude global
-- differentiability.
/-- Corollary 18.8: on a real Hilbert space, if `f, g ∈ Γ₀(H)`, if `f` is
finite everywhere, supercoercive, and Fréchet differentiable on `H`, then the finite-valued
representative of `f □ g` is Fréchet differentiable on `H`. -/
theorem differentiable_infimalConvolution_toReal_of_mem_gammaZero_of_supercoercive_of_differentiable
    (f g : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hfin : ∀ x : H, (f x : EReal) < ⊤)
    (hsuper : Supercoercive f.asEReal)
    (hdiff : Differentiable ℝ (toRealRepresentative f)) :
    Differentiable ℝ (infimalConvolutionToReal f g) := by
  intro x
  obtain ⟨hproper, hgamma⟩ :=
    isProper_and_mem_gamma_infimalConvolution_of_supercoercive_or_coercive_bddBelow f g hf hg
      (Or.inl hsuper)
  -- Since `f` is finite everywhere, `f □ g` is finite everywhere.
  have hx : x ∈ dom (f □ₑ g) := by
    obtain ⟨z, hz⟩ := hg.2.nonempty
    have hle : (f □ₑ g) x ≤ (f (x - z) : EReal) + (g z : EReal) := by
      refine iInf_le_of_le (x - z) ?_
      rw [sub_sub_cancel]
    exact hle.trans_lt (EReal.add_lt_top (hfin _).ne (mem_effectiveDomain_iff.1 hz).ne)
  obtain ⟨y, hEq⟩ :=
    infimalConvolution_exact_of_supercoercive_or_coercive_bddBelow f g hf hg (Or.inl hsuper) hx
  have hycont : y ∈ cont f := by
    refine continuousPoint_of_mem_interior_effectiveDomain_of_mem_gammaZero hf ?_
    rw [show effectiveDomain f = Set.univ from Set.eq_univ_of_forall hfin, interior_univ]
    exact Set.mem_univ y
  exact (differentiableAt_infimalConvolution_toReal_of_value_eq_of_differentiableAt hf hg hproper
    hgamma hx hEq ⟨hycont, hdiff y⟩).2

end DifferentiabilityOfInfimalConvolutions

end ERealFunction
