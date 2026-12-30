/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_10.ch4_sec4_10_definition_4_10_extra_1
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_10.ch4_sec4_10_definition_4_10_extra_2
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_10.ch4_sec4_10_lemma_4_50

open Matrix
open scoped Matrix NonnegativeRankNotation

section LinearOrderedField

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Nonnegative row and column scalings preserve entrywise nonnegativity, even after reindexing
rows and columns. -/
theorem row_col_scaling_reindex_nonneg
    (S : Matrix m n R)
    (σ : Equiv.Perm m)
    (τ : Equiv.Perm n)
    (r : m → R)
    (c : n → R)
    (hS_nonneg : 0 ≤ S)
    (hr : ∀ i, 0 ≤ r i)
    (hc : ∀ j, 0 ≤ c j) :
    0 ≤ diagonal r * (S.reindex σ τ) * diagonal c := by
  intro i j
  -- Evaluate the transformed entry and multiply the three nonnegative factors.
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simpa [Matrix.reindex_apply, mul_assoc] using
    mul_nonneg (mul_nonneg (hr i) (hS_nonneg (σ.symm i) (τ.symm j))) (hc j)

/-- Positive row and column scalings preserve entrywise nonnegativity after row and column
reindexing. -/
theorem row_col_scaling_reindex_nonneg_of_pos
    (S : Matrix m n R)
    (σ : Equiv.Perm m)
    (τ : Equiv.Perm n)
    (r : m → R)
    (c : n → R)
    (hS_nonneg : 0 ≤ S)
    (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) :
    0 ≤ diagonal r * (S.reindex σ τ) * diagonal c :=
  row_col_scaling_reindex_nonneg S σ τ r c hS_nonneg
    (fun i ↦ le_of_lt (hr i))
    (fun j ↦ le_of_lt (hc j))

/-- A nonnegative factorization transports across row/column reindexing and nonnegative diagonal
scalings. -/
theorem has_nonnegative_rank_factorization_row_col_scaling_reindex
    {t : ℕ}
    {S : Matrix m n R}
    (σ : Equiv.Perm m)
    (τ : Equiv.Perm n)
    (r : m → R)
    (c : n → R)
    (hr : ∀ i, 0 ≤ r i)
    (hc : ∀ j, 0 ≤ c j)
    (hfact : has_nonnegative_rank_factorization S t) :
    has_nonnegative_rank_factorization (diagonal r * (S.reindex σ τ) * diagonal c) t := by
  rcases (has_nonnegative_rank_factorization_iff).1 hfact with ⟨F, W, hF, hW, hmul⟩
  have hreindex_mul :
      (F.reindex σ (Equiv.refl _)) * (W.reindex (Equiv.refl _) τ) = S.reindex σ τ := by
    -- Reindexing the two factors separately is the same as reindexing their product.
    calc
      (F.reindex σ (Equiv.refl _)) * (W.reindex (Equiv.refl _) τ)
          = (F * W).reindex σ τ := by
              simpa [Matrix.reindex_apply] using
                (Matrix.submatrix_mul_equiv F W σ.symm (Equiv.refl (Fin t)) τ.symm)
      _ = S.reindex σ τ := by
        rw [← hmul]
  refine (has_nonnegative_rank_factorization_iff).2 ?_
  refine ⟨diagonal r * (F.reindex σ (Equiv.refl _)),
    (W.reindex (Equiv.refl _) τ) * diagonal c, ?_, ?_, ?_⟩
  · intro i j
    -- The left factor only scales reindexed rows, so nonnegativity is entrywise immediate.
    rw [Matrix.diagonal_mul]
    simpa [Matrix.reindex_apply] using mul_nonneg (hr i) (hF (σ.symm i) j)
  · intro i j
    -- The right factor only scales reindexed columns, so nonnegativity is also entrywise.
    rw [Matrix.mul_diagonal]
    simpa [Matrix.reindex_apply] using mul_nonneg (hW i (τ.symm j)) (hc j)
  · -- Normalize the transported product back to the target scaled-and-reindexed matrix.
    calc
      diagonal r * (S.reindex σ τ) * diagonal c
          = diagonal r * ((F.reindex σ (Equiv.refl _)) * (W.reindex (Equiv.refl _) τ)) *
              diagonal c := by
              rw [hreindex_mul]
      _ = (diagonal r * (F.reindex σ (Equiv.refl _))) *
            ((W.reindex (Equiv.refl _) τ) * diagonal c) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc]

omit [IsStrictOrderedRing R] in
/-- Helper for Lemma 4.49: reindexing back and applying reciprocal diagonal scalings recovers the
original matrix. -/
lemma undo_row_col_scaling_reindex
    (S : Matrix m n R)
    (σ : Equiv.Perm m)
    (τ : Equiv.Perm n)
    (r : m → R)
    (c : n → R)
    (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) :
    diagonal (fun i ↦ (r (σ i))⁻¹) *
        ((diagonal r * (S.reindex σ τ) * diagonal c).reindex σ.symm τ.symm) *
        diagonal (fun j ↦ (c (τ j))⁻¹) =
      S := by
  ext i j
  have hr_ne : r (σ i) ≠ 0 := ne_of_gt (hr (σ i))
  have hc_ne : c (τ j) ≠ 0 := ne_of_gt (hc (τ j))
  -- Evaluate the entry after reindexing back, so the inverse scalings cancel explicitly.
  simp [Matrix.reindex_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hr_ne, hc_ne, mul_assoc]

/-- Positive row and column scalings together with row/column reindexing preserve nonnegative
rank. This is the generic matrix-equivalence lemma underlying Lemma 4.49. -/
theorem nonnegative_rank_eq_of_matrix_row_col_scaling_reindex
    (S : Matrix.Nonnegative m n R)
    (σ : Equiv.Perm m)
    (τ : Equiv.Perm n)
    (r : m → R)
    (c : n → R)
    (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) :
    rank₊
      ⟨diagonal r * ((S : Matrix m n R).reindex σ τ) * diagonal c,
        row_col_scaling_reindex_nonneg_of_pos (S : Matrix m n R) σ τ r c S.2 hr hc⟩ =
      rank₊ S := by
  let T : Matrix.Nonnegative m n R :=
    ⟨diagonal r * ((S : Matrix m n R).reindex σ τ) * diagonal c,
      row_col_scaling_reindex_nonneg_of_pos (S : Matrix m n R) σ τ r c S.2 hr hc⟩
  let rinv : m → R := fun i ↦ (r (σ i))⁻¹
  let cinv : n → R := fun j ↦ (c (τ j))⁻¹
  have hforward :
      rank₊ T ≤ rank₊ S := by
    have hleast := nonnegative_rank_isLeast S
    -- Transport a minimal factorization of `S` to a factorization of the transformed matrix.
    exact nonnegative_rank_le_of_has_nonnegative_rank_factorization
      (has_nonnegative_rank_factorization_row_col_scaling_reindex σ τ r c
        (fun i ↦ le_of_lt (hr i))
        (fun j ↦ le_of_lt (hc j))
        hleast.1)
  have hreverse :
      rank₊ S ≤ rank₊ T := by
    have hleast := nonnegative_rank_isLeast T
    have hback :
        has_nonnegative_rank_factorization
          (diagonal rinv * ((T : Matrix m n R).reindex σ.symm τ.symm) * diagonal cinv)
          (rank₊ T) := by
      -- Apply the same transport lemma to the inverse permutations and reciprocal scalings.
      exact has_nonnegative_rank_factorization_row_col_scaling_reindex σ.symm τ.symm rinv cinv
        (fun i ↦ le_of_lt (inv_pos.mpr (hr (σ i))))
        (fun j ↦ le_of_lt (inv_pos.mpr (hc (τ j))))
        hleast.1
    have hback_eq :
        has_nonnegative_rank_factorization (S : Matrix m n R)
          (rank₊ T) := by
      have hundo :
          diagonal rinv * ((T : Matrix m n R).reindex σ.symm τ.symm) * diagonal cinv =
            (S : Matrix m n R) := by
        -- The inverse transport really reconstructs the original matrix.
        simpa [T, rinv, cinv, Matrix.reindex_apply] using
          (undo_row_col_scaling_reindex (S := (S : Matrix m n R)) σ τ r c hr hc)
      rw [hundo] at hback
      exact hback
    exact nonnegative_rank_le_of_has_nonnegative_rank_factorization hback_eq
  -- The two transported minimal factorizations give both inequalities.
  simpa [T] using le_antisymm hforward hreverse

end LinearOrderedField

/-- Special case of Lemma 4.49. Two slack matrices that differ only by row and column permutations together with
positive row and column scalings have the same nonnegative rank. -/
theorem nonnegative_rank_eq_of_row_col_scaling_reindex
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (vertices : Fin p → Fin n → ℝ)
    (A' : Matrix (Fin m) (Fin n) ℝ)
    (b' : Fin m → ℝ)
    (vertices' : Fin p → Fin n → ℝ)
    (σ : Equiv.Perm (Fin m))
    (τ : Equiv.Perm (Fin p))
    (r : Fin m → ℝ)
    (c : Fin p → ℝ)
    (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j)
    (hS_nonneg : 0 ≤ slack_matrix A b vertices)
    (hscaled :
      slack_matrix A' b' vertices' =
        diagonal r * (slack_matrix A b vertices).reindex σ τ * diagonal c) :
    rank₊
      ⟨slack_matrix A' b' vertices', by
        rw [hscaled]
        exact row_col_scaling_reindex_nonneg_of_pos
          (slack_matrix A b vertices) σ τ r c hS_nonneg hr hc⟩ =
      rank₊ ⟨slack_matrix A b vertices, hS_nonneg⟩ := by
  simpa [hscaled] using nonnegative_rank_eq_of_matrix_row_col_scaling_reindex
    ⟨slack_matrix A b vertices, hS_nonneg⟩ σ τ r c hr hc

section SlackRank

variable {m n k p q : ℕ} {P : Set (Fin n → ℝ)}
  {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {C : Matrix (Fin k) (Fin n) ℝ} {d : Fin k → ℝ}
  {v : Fin p → Fin n → ℝ} {w : Fin q → Fin n → ℝ}

/-- Slack at the vertices is nonnegative for any description of the polytope. -/
lemma slack_nonneg_of_description
    (hA : P = polyhedron_le_set A b) (hv : Set.range v = P.extremePoints ℝ) :
    0 ≤ slack_matrix A b v := by
  apply slack_matrix_nonneg
  intro j
  apply mem_polyhedron_le_set_iff.mp
  rw [← hA]
  apply extremePoints_subset (𝕜 := ℝ)
  rw [← hv]
  exact Set.mem_range_self j

/-- Lemma 4.50 supplies one row of L for each inequality of the second system.
The map between column indices need not be injective or surjective. -/
private theorem slack_rank_le_of_pos_dim
    (hP : P.IsPolytope ℝ) (hdim : 0 < polyhedronDim P)
    (hA : P = polyhedron_le_set A b) (hC : P = polyhedron_le_set C d)
    (hv : Set.range v = P.extremePoints ℝ) (hw : Set.range w = P.extremePoints ℝ) :
    rank₊ ⟨slack_matrix C d w, slack_nonneg_of_description hC hw⟩ ≤
      rank₊ ⟨slack_matrix A b v, slack_nonneg_of_description hA hv⟩ := by
  have hrows (i : Fin k) : ∃ u : Fin m → ℝ, 0 ≤ u ∧ u ᵥ* A = C i ∧ u ⬝ᵥ b = d i := by
    apply (valid_inequality_iff_exists_exact_nonneg_row_multiplier_of_polytope_pos_dim
      A b (C i) (d i) (hA ▸ hP) (hA ▸ hdim)).mp
    rw [← hA, hC]
    exact fun _ hx ↦ (mem_polyhedron_le_set_iff.mp hx) i
  choose u hu hrow hrhs using hrows
  let L : Matrix (Fin k) (Fin m) ℝ := u
  have hcols (j : Fin q) : ∃ a, v a = w j := by
    change w j ∈ Set.range v
    rw [hv, ← hw]
    exact Set.mem_range_self j
  choose f hf using hcols
  let S : Matrix.Nonnegative (Fin m) (Fin p) ℝ :=
    ⟨slack_matrix A b v, slack_nonneg_of_description hA hv⟩
  have hslack : slack_matrix C d w = L * (slack_matrix A b v).submatrix id f := by
    ext i j
    change d i - C i ⬝ᵥ w j = u i ⬝ᵥ (b - A *ᵥ v (f j))
    rw [hf, dotProduct_sub, Matrix.dotProduct_mulVec, hrow, hrhs]
  obtain ⟨F, W, hF, hW, hFW⟩ := (nonnegative_rank_isLeast S).1
  change slack_matrix A b v = F * W at hFW
  apply nonnegative_rank_le_of_has_nonnegative_rank_factorization
  refine ⟨L * F, W.submatrix id f, ?_, fun i j ↦ hW i (f j), ?_⟩
  · intro i j
    rw [Matrix.zero_apply, Matrix.mul_apply]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hu i a) (hF a j)
  · change slack_matrix C d w = _
    rw [hslack, Matrix.mul_assoc]
    exact congrArg (fun M ↦ L * M.submatrix id f) hFW

/-- Lemma 4.49 in positive dimension, with arbitrary systems and vertex listings. -/
theorem slack_nonnegative_rank_eq_of_pos_dim
    (hP : P.IsPolytope ℝ) (hdim : 0 < polyhedronDim P)
    (hA : P = polyhedron_le_set A b) (hC : P = polyhedron_le_set C d)
    (hv : Set.range v = P.extremePoints ℝ) (hw : Set.range w = P.extremePoints ℝ) :
    rank₊ ⟨slack_matrix A b v, slack_nonneg_of_description hA hv⟩ =
      rank₊ ⟨slack_matrix C d w, slack_nonneg_of_description hC hw⟩ :=
  le_antisymm (slack_rank_le_of_pos_dim hP hdim hC hA hw hv)
    (slack_rank_le_of_pos_dim hP hdim hA hC hv hw)

/-- Width zero is admissible precisely for the zero matrix. -/
theorem nonnegative_rank_eq_zero_iff (S : Matrix.Nonnegative (Fin m) (Fin p) ℝ) :
    rank₊ S = 0 ↔ S.val = 0 := by
  constructor
  · intro h
    have hfact : has_nonnegative_rank_factorization S.val (rank₊ S) :=
      (nonnegative_rank_isLeast S).1
    rw [h] at hfact
    obtain ⟨F, W, _, _, hFW⟩ := hfact
    rw [hFW]
    ext
    simp [Matrix.mul_apply]
  · intro h
    apply Nat.eq_zero_of_le_zero
    apply nonnegative_rank_le_of_has_nonnegative_rank_factorization
    exact ⟨0, 0, le_rfl, le_rfl, by simpa using h⟩

/-- In dimension zero all columns coincide. This also covers the empty vertex list. -/
private lemma slack_rank_le_one_of_dim_zero
    (hdim : polyhedronDim P = 0)
    (hA : P = polyhedron_le_set A b) (hv : Set.range v = P.extremePoints ℝ) :
    rank₊ ⟨slack_matrix A b v, slack_nonneg_of_description hA hv⟩ ≤ 1 := by
  cases isEmpty_or_nonempty (Fin p) with
  | inl hempty =>
    refine le_trans ?_ (Nat.zero_le 1)
    apply le_of_eq
    apply (nonnegative_rank_eq_zero_iff _).mpr
    ext i j
    exact isEmptyElim j
  | inr hne =>
    obtain ⟨a⟩ := hne
    have hmem (j : Fin p) : v j ∈ P := by
      apply extremePoints_subset (𝕜 := ℝ)
      rw [← hv]
      exact Set.mem_range_self j
    have hconst (j : Fin p) : v j = v a := by
      by_contra hne
      have hpos : 0 < polyhedronDim P := by
        rw [polyhedronDim, direction_affineSpan, Module.finrank_pos_iff_exists_ne_zero]
        refine ⟨⟨v j -ᵥ v a, vsub_mem_vectorSpan ℝ (hmem j) (hmem a)⟩, ?_⟩
        exact fun h ↦ hne (vsub_eq_zero_iff_eq.mp (congrArg Subtype.val h))
      exact (ne_of_gt hpos) hdim
    apply nonnegative_rank_le_of_has_nonnegative_rank_factorization
    refine ⟨fun i _ ↦ slack_matrix A b v i a, fun _ _ ↦ 1,
      fun i _ ↦ slack_nonneg_of_description hA hv i a, fun _ _ ↦ zero_le_one, ?_⟩
    ext i j
    change slack_matrix A b v i j = _
    simp [Matrix.mul_apply, hconst j]

/-- If the width of a nonnegative factorization must be positive, its smallest
possible value is exactly the larger of one and the usual nonnegative rank. -/
theorem isLeast_positive_nonnegative_factorization
    (S : Matrix.Nonnegative (Fin m) (Fin p) ℝ) :
    IsLeast {t : ℕ | 0 < t ∧ has_nonnegative_rank_factorization S.val t}
      (max 1 (rank₊ S)) := by
  refine ⟨⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩, ?_⟩
  · by_cases hz : rank₊ S = 0
    · rw [hz, max_eq_left (Nat.zero_le 1)]
      exact ⟨0, 0, le_rfl, le_rfl, by simpa using (nonnegative_rank_eq_zero_iff S).mp hz⟩
    · rw [max_eq_right (Nat.pos_of_ne_zero hz)]
      exact (nonnegative_rank_isLeast S).1
  · exact fun _ ht ↦ max_le ht.1 ((nonnegative_rank_isLeast S).2 ht.2)

/-- Lemma 4.49 for arbitrary descriptions when widths are positive.
With width zero admitted, the precise criterion follows below. -/
theorem slack_positive_width_rank_eq
    (hP : P.IsPolytope ℝ)
    (hA : P = polyhedron_le_set A b) (hC : P = polyhedron_le_set C d)
    (hv : Set.range v = P.extremePoints ℝ) (hw : Set.range w = P.extremePoints ℝ) :
    max 1 (rank₊ ⟨slack_matrix A b v, slack_nonneg_of_description hA hv⟩) =
      max 1 (rank₊ ⟨slack_matrix C d w, slack_nonneg_of_description hC hw⟩) := by
  rcases Nat.eq_zero_or_pos (polyhedronDim P) with hdim | hdim
  · rw [max_eq_left (slack_rank_le_one_of_dim_zero hdim hA hv),
        max_eq_left (slack_rank_le_one_of_dim_zero hdim hC hw)]
  · rw [slack_nonnegative_rank_eq_of_pos_dim hP hdim hA hC hv hw]

/-- Exact form of Lemma 4.49 with the library's width-zero convention.
The two ranks differ exactly when just one of the slack matrices vanishes. -/
theorem slack_nonnegative_rank_eq_iff
    (hP : P.IsPolytope ℝ)
    (hA : P = polyhedron_le_set A b) (hC : P = polyhedron_le_set C d)
    (hv : Set.range v = P.extremePoints ℝ) (hw : Set.range w = P.extremePoints ℝ) :
    rank₊ ⟨slack_matrix A b v, slack_nonneg_of_description hA hv⟩ =
      rank₊ ⟨slack_matrix C d w, slack_nonneg_of_description hC hw⟩ ↔
      (slack_matrix A b v = 0 ↔ slack_matrix C d w = 0) := by
  have hm := slack_positive_width_rank_eq hP hA hC hv hw
  have ha := nonnegative_rank_eq_zero_iff ⟨slack_matrix A b v, slack_nonneg_of_description hA hv⟩
  have hc := nonnegative_rank_eq_zero_iff ⟨slack_matrix C d w, slack_nonneg_of_description hC hw⟩
  change _ ↔ slack_matrix A b v = 0 at ha
  change _ ↔ slack_matrix C d w = 0 at hc
  rw [← ha, ← hc]
  omega

end SlackRank

/-- Counterexample to unconditional invariance if width zero is allowed.
Adding the redundant inequality x ≤ 1 to x ≤ 0, −x ≤ 0 changes the rank from 0 to 1. -/
theorem slack_rank_singleton_counterexample :
    let P := ({0} : Set (Fin 1 → ℝ))
    let A : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
    let C : Matrix (Fin 3) (Fin 1) ℝ := !![1; -1; 1]
    let d : Fin 3 → ℝ := ![0, 0, 1]
    let v : Fin 1 → Fin 1 → ℝ := fun _ ↦ 0
    P.IsPolytope ℝ ∧
    ∃ (hA : P = polyhedron_le_set A 0) (hC : P = polyhedron_le_set C d)
      (hv : Set.range v = P.extremePoints ℝ),
      rank₊ ⟨slack_matrix A 0 v, slack_nonneg_of_description hA hv⟩ = 0 ∧
      rank₊ ⟨slack_matrix C d v, slack_nonneg_of_description hC hv⟩ = 1 := by
  intro P A C d v
  have hA : P = polyhedron_le_set A 0 := by
    ext x
    rw [mem_polyhedron_le_set_iff, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      simp
    · intro h
      funext j
      fin_cases j
      have h₀ := h 0
      have h₁ := h 1
      norm_num [A, Matrix.mulVec, dotProduct] at h₀ h₁ ⊢
      linarith
  have hC : P = polyhedron_le_set C d := by
    ext x
    rw [mem_polyhedron_le_set_iff, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      intro i
      fin_cases i <;> norm_num [d]
    · intro h
      funext j
      fin_cases j
      have h₀ := h 0
      have h₁ := h 1
      norm_num [C, d, Matrix.mulVec, dotProduct] at h₀ h₁ ⊢
      linarith
  have hv : Set.range v = P.extremePoints ℝ := by
    simp [P, v, extremePoints_singleton]
  have hP : P.IsPolytope ℝ := ⟨P, Set.finite_singleton _, by simp [P]⟩
  refine ⟨hP, hA, hC, hv, ?_, ?_⟩
  · apply (nonnegative_rank_eq_zero_iff _).mpr
    change slack_matrix A 0 v = 0
    ext i j
    simp [v]
  · apply le_antisymm
    · exact slack_rank_le_one_of_dim_zero (by simp [P, polyhedronDim, direction_affineSpan]) hC hv
    · apply Nat.pos_of_ne_zero
      intro h
      have hz : slack_matrix C d v = 0 := (nonnegative_rank_eq_zero_iff _).mp h
      have he := congrArg (fun M : Matrix (Fin 3) (Fin 1) ℝ ↦ M 2 0) hz
      norm_num [v, d] at he
      exact one_ne_zero (show (1 : ℝ) = 0 from he)
