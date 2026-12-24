/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Definition_20_20
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap21.Theorem_21_8

open scoped InnerProductSpace

universe u

namespace SetValuedOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

-- Proof sketch: by Zorn's lemma, take a maximal element `B` among the monotone extensions of `A`
-- whose domain lies in the closed convex hull of `A.dom`. If `(x, u)` is monotonically related to
-- `B`, the Debrunner--Flor theorem for `B` and `w = x + u` gives `z` in that hull such that
-- `(z, w - z)` is monotonically related to `B`. So `(z, w - z)` belongs to `B`, and comparing it
-- with `(x, u)` gives `z = x`.
/-- Theorem 21.9: if `A : H → 2^H` is monotone with nonempty graph, then there exists a
maximally monotone extension `Atilde` of `A` such that
`Atilde.dom ⊆ closure (convexHull ℝ A.dom)`, written with the canonical extension relation
`A ≤ Atilde`. The closure cannot be omitted: the zero operator on the open interval `(0, 1)` of the
real line has no maximally monotone extension whose domain lies in `(0, 1)`. -/
theorem exists_isMaximallyMonotone_extension_dom_subset_closure_convexHull_dom
    (A : SetValuedOperator H H) (hA_mono : A.IsMonotone) (hA_graph : (gra A).Nonempty) :
    ∃ Atilde ≥ A, Maximal IsMonotone Atilde ∧
      Atilde.dom ⊆ closure (convexHull ℝ A.dom) := by
  let S : Set (SetValuedOperator H H) :=
    {B | B.IsMonotone ∧ B.dom ⊆ closure (convexHull ℝ A.dom)}
  -- Unions of chains stay in `S`.
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ B ∈ c, ∃ U ∈ S, ∀ B ∈ c, B ≤ U := by
    intro c hcS hc _ _
    refine ⟨fun x ↦ ⋃ B ∈ c, B x, ⟨?_, ?_⟩, fun B hB x u hu ↦ Set.mem_biUnion hB hu⟩
    · intro x u y v hu hv
      obtain ⟨B₁, hB₁, hu⟩ := Set.mem_iUnion₂.1 hu
      obtain ⟨B₂, hB₂, hv⟩ := Set.mem_iUnion₂.1 hv
      rcases hc.total hB₁ hB₂ with hle | hle
      · exact (hcS hB₂).1 (hle x hu) hv
      · exact (hcS hB₁).1 hu (hle y hv)
    · rintro x ⟨u, hu⟩
      obtain ⟨B, hB, hu⟩ := Set.mem_iUnion₂.1 hu
      exact (hcS hB).2 ⟨u, hu⟩
  obtain ⟨B, hAB, hBmax⟩ := zorn_le_nonempty₀ S hchain A
    ⟨hA_mono, (subset_convexHull ℝ _).trans subset_closure⟩
  obtain ⟨hBmono, hBdom⟩ := hBmax.1
  refine ⟨B, hAB, ⟨hBmono, fun B' hB'mono hBB' x u hu ↦ ?_⟩, hBdom⟩
  have hBgraph : (gra B).Nonempty := by
    obtain ⟨p, hp⟩ := hA_graph
    exact ⟨p, hAB p.1 hp⟩
  -- The Debrunner--Flor theorem for `B` and `w = x + u`.
  obtain ⟨z, hz, hznonneg⟩ :=
    exists_mem_closureConvexHullDom_fitzpatrick_le_pairing_zero B hBmono hBgraph (x + u)
  have hzrel : ∀ {y v : H}, v ∈ B y → 0 ≤ ⟪y - z, v - (x + u - z)⟫_ℝ := fun {y v} hv ↦
    EReal.coe_nonneg.1 (hznonneg.trans (iInf_le (fun p : gra B ↦
      ((⟪p.1.1 - z, p.1.2 - (x + u - z)⟫_ℝ : ℝ) : EReal)) ⟨(y, v), hv⟩))
  -- Adding `(z, w - z)` to `B` stays in `S`, so the point already belongs to `B`.
  have hzB : x + u - z ∈ B z := by
    let B₁ : SetValuedOperator H H := fun y ↦ B y ∪ {v | y = z ∧ v = x + u - z}
    refine hBmax.2 (y := B₁) ⟨?_, ?_⟩ (fun y v hv ↦ Or.inl hv) z (Or.inr ⟨rfl, rfl⟩)
    · rintro a b c d (hb | hb) (hd | hd)
      · exact hBmono hb hd
      · obtain ⟨hc, hd⟩ : c = z ∧ d = x + u - z := hd
        rw [hc, hd]
        exact hzrel hb
      · obtain ⟨ha, hb⟩ : a = z ∧ b = x + u - z := hb
        have h := hzrel hd
        rw [ha, hb]
        rwa [← neg_sub z c, ← neg_sub (x + u - z) d, inner_neg_neg] at h
      · obtain ⟨ha, -⟩ : a = z ∧ b = x + u - z := hb
        obtain ⟨hc, -⟩ : c = z ∧ d = x + u - z := hd
        rw [ha, hc, sub_self, inner_zero_left]
    · rintro y ⟨v, hv | hv⟩
      · exact hBdom ⟨v, hv⟩
      · obtain ⟨hy, -⟩ : y = z ∧ v = x + u - z := hv
        rw [hy]
        exact closure_minimal (convexHull_min hBdom (convex_convexHull ℝ _).closure)
          isClosed_closure hz
  -- Compare this point with `(x, u)`.
  have hcompare : 0 ≤ ⟪z - x, x + u - z - u⟫_ℝ := hB'mono (hBB' z hzB) hu
  rw [show x + u - z - u = -(z - x) by abel, inner_neg_right, neg_nonneg,
    real_inner_self_nonpos, sub_eq_zero] at hcompare
  rw [hcompare, add_sub_cancel_left] at hzB
  exact hzB

end SetValuedOperator
