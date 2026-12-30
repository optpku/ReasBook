/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_9.ch3_sec3_9_theorem_3_30

open scoped Matrix

-- Semantic search tool `lean_leansearch` was unavailable in this environment; this file reuses
-- the local Chapter 3 mixed equality/inequality API from Theorem 3.30 directly.

section Corollary_3_31

/-- Helper for Corollary 3.31: an equality certificate indexed by `Fin 0` contributes nothing to
the row/vector pair coming from Theorem 3.30. -/
lemma zero_equality_certificate_vanishes
    {n m : ℕ}
    (u : Fin 0 → ℝ)
    (lam : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (j : Fin m) :
    (lam • A j + u ᵥ* (0 : Matrix (Fin 0) (Fin n) ℝ),
        lam * b j + u ⬝ᵥ (0 : Fin 0 → ℝ)) =
      (lam • A j, lam * b j) := by
  -- Both certificate contributions are indexed by the empty type, so they simplify to zero.
  simp

/-- Corollary 3.31. Let `P` be a full-dimensional polyhedron and let `A *ᵥ x ≤ b` and
`C *ᵥ x ≤ d` be minimal representations of `P`. Then `A *ᵥ x ≤ b` is uniquely defined up to
multiplying inequalities by a positive scalar, equivalently up to permuting the rows and rescaling
each corresponding inequality by a positive scalar. -/
theorem full_dimensional_minimal_representation_unique_up_to_permutation_and_positive_scaling
    {n mA mC : ℕ}
    (P : Set (Fin n → ℝ))
    (A : Matrix (Fin mA) (Fin n) ℝ)
    (b : Fin mA → ℝ)
    (C : Matrix (Fin mC) (Fin n) ℝ)
    (d : Fin mC → ℝ)
    (hAmin :
      is_minimal_representation
        P
        (0 : Matrix (Fin 0) (Fin n) ℝ)
        (0 : Fin 0 → ℝ)
        A
        b)
    (hCmin :
      is_minimal_representation
        P
        (0 : Matrix (Fin 0) (Fin n) ℝ)
        (0 : Fin 0 → ℝ)
        C
        d) :
    ∃ σ : Fin mA ≃ Fin mC,
      ∀ j : Fin mA,
        ∃ lam : ℝ,
          0 < lam ∧
            (C (σ j), d (σ j)) = (lam • A j, lam * b j) := by
  -- Route correction: keep the theorem-3.30 skeleton and only erase the `Fin 0` equality
  -- certificate at the end, rather than hiding the specialization inside one global `simpa`.
  obtain ⟨σ, hσ⟩ :=
    minimal_representation_facet_rows_permutation_scaling_and_equalities
      P
      (0 : Matrix (Fin 0) (Fin n) ℝ)
      (0 : Fin 0 → ℝ)
      A
      b
      (0 : Matrix (Fin 0) (Fin n) ℝ)
      (0 : Fin 0 → ℝ)
      C
      d
      hAmin
      hCmin
  refine ⟨σ, ?_⟩
  intro j
  -- Each matched inequality row comes with a positive scalar and an equality-row certificate.
  obtain ⟨lam, hlam_pos, u, hu⟩ := hσ j
  refine ⟨lam, hlam_pos, ?_⟩
  -- The equality-row certificate vanishes because the pure-inequality specialization has no
  -- equality rows at all.
  calc
    (C (σ j), d (σ j)) =
        (lam • A j + u ᵥ* (0 : Matrix (Fin 0) (Fin n) ℝ),
          lam * b j + u ⬝ᵥ (0 : Fin 0 → ℝ)) := hu
    _ = (lam • A j, lam * b j) := zero_equality_certificate_vanishes u lam A b j

end Corollary_3_31

/-- In full dimension a row tight everywhere on P would be tight everywhere in the
ambient space, contradicting its deletion witness. -/
lemma textbookMinimal_of_full_dimensional331
    {n m : ℕ} {P : Set (Fin n → ℝ)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hfull : affineSpan ℝ P = ⊤) (hP : P = polyhedron_le_set A b)
    (hirr : ∀ i, is_irredundant_row A b i) :
    TextbookMinimal330 P (0 : Matrix (Fin 0) (Fin n) ℝ) 0 A b := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hP]
    ext x
    change A *ᵥ x ≤ b ↔ A *ᵥ x ≤ b ∧ (0 : Matrix (Fin 0) _ ℝ) *ᵥ x = 0
    simp
  · intro i
    obtain ⟨y,_,hy⟩ := hirr i
    by_contra! hn
    have ht : P ⊆ {x | A i ⬝ᵥ x = b i} := by
      intro x hx
      have hx' : x ∈ polyhedron_le_set A b := hP ▸ hx
      exact le_antisymm (hx' i) (hn x hx)
    have he := affineSpan_subset_hyperplane_of_subset ht
    rw [hfull] at he
    exact hy.ne' (he (show y ∈ (⊤ : AffineSubspace ℝ (Fin n → ℝ)) by simp))
  · refine ⟨fun i => Fin.elim0 i, fun i => ?_⟩
    obtain ⟨x,hx,h⟩ := hirr i
    exact ⟨x,by simp,hx,h⟩

/-- Corollary 3.31 with ordinary row deletion as the sole minimality test. -/
theorem textbook_uniqueness331
    {n m k : ℕ} {P : Set (Fin n → ℝ)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {C : Matrix (Fin k) (Fin n) ℝ} {d : Fin k → ℝ}
    (hfull : affineSpan ℝ P = ⊤) (hA : P = polyhedron_le_set A b)
    (hC : P = polyhedron_le_set C d)
    (ha : ∀ i, is_irredundant_row A b i) (hc : ∀ i, is_irredundant_row C d i) :
    ∃ σ : Fin m ≃ Fin k, ∀ j, ∃ t : ℝ, 0 < t ∧
      (C (σ j), d (σ j)) = (t • A j, t * b j) := by
  have hn : P.Nonempty := by
    by_contra h
    simp [Set.not_nonempty_iff_eq_empty.mp h] at hfull
  exact full_dimensional_minimal_representation_unique_up_to_permutation_and_positive_scaling
    P A b C d ((textbookMinimal_of_full_dimensional331 hfull hA ha).to_structural hn)
    ((textbookMinimal_of_full_dimensional331 hfull hC hc).to_structural hn)

/-- In full dimension there is no difference between the former structural
premise and the row-deletion definition for a pure inequality system. -/
theorem row_deletion_iff_structural331
    {n m : ℕ} {P : Set (Fin n → ℝ)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hfull : affineSpan ℝ P = ⊤) (hP : P = polyhedron_le_set A b) :
    (∀ i, is_irredundant_row A b i) ↔
      is_minimal_representation P (0 : Matrix (Fin 0) (Fin n) ℝ) 0 A b := by
  have hn : P.Nonempty := by
    by_contra h
    simp [Set.not_nonempty_iff_eq_empty.mp h] at hfull
  rw [← textbook_minimal_iff_structural330 hn]
  refine ⟨textbookMinimal_of_full_dimensional331 hfull hP,fun h i => ?_⟩
  obtain ⟨x,_,hx,hi⟩ := h.irredundant.inequalities i
  exact ⟨x,hx,hi⟩
