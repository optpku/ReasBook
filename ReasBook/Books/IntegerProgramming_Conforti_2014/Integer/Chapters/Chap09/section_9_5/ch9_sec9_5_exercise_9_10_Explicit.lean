/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Search

/-! Exercise 9.10. A fully specified finite search bound.

The supporting proofs in this file specialize the ReasBook proofs for Exercise 1.9
(LinearSystem), Theorem 3.38, Lemma 4.35, Theorem 4.36 and Corollary 4.37.
Those files keep the helper lemmas private and hide the polynomial behind
existentials. We retain the explicit witness throughout, skipping the rational
second-block estimate as the pure integer application has no such variables.

The algorithm needs no external witness or constants. The bound applies to
witness encoding size only. Exhaustive search over this interval is expensive.
-/
open scoped BigOperators Matrix

namespace FlatnessBits.BranchSearch.Explicit

/-- From Exercise 1.9. -/
def linearBound (s : ℕ) : ℕ := 40 * (s + 1)^5

/-- The shift and cube in Theorem 3.38. -/
def vertexBound (s : ℕ) : ℕ := linearBound ((s + 3)^3)

/-- Lemma 4.35 uses the same bound for vertices and rescaled rays. -/
def blockBound (s : ℕ) : ℕ :=
  s * (vertexBound (s + 3) + s * vertexBound (s + 3) + s + 4)

private noncomputable def lin : Polynomial ℕ := Polynomial.C 40 * (Polynomial.X + 1)^5
private noncomputable def vr : Polynomial ℕ := lin.comp ((Polynomial.X + 3)^3)

private lemma vr_eval (s : ℕ) : vr.eval s = vertexBound s := by
  simp [vr, lin, vertexBound, linearBound]

/- Exercise 1.9. We only need square systems. -/
private lemma existsDotProductRepresentation
    {ι R : Type*} [Fintype ι] [CommSemiring R]
    (f : (ι → R) →ₗ[R] R) :
    ∃ u : ι → R, ∀ x : ι → R, u ⬝ᵥ x = f x := by
  classical

  refine ⟨fun i ↦ f (fun j ↦ if i = j then 1 else 0), ?_⟩
  intro x
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp only [dotProduct, smul_eq_mul, mul_comm]

private lemma memRangeMulVecLin_iff
    {m n R : Type*} [Fintype n] [CommSemiring R]
    (A : Matrix m n R) (b : m → R) :
    b ∈ LinearMap.range A.mulVecLin ↔ ∃ x : n → R, A *ᵥ x = b := by
  constructor
  · rintro ⟨x, hx⟩
    have hmul : A *ᵥ x = b := by
      simpa only [Matrix.mulVecLin_apply] using hx
    exact ⟨x, hmul⟩
  · rintro ⟨x, hx⟩
    have hmul : A.mulVecLin x = b := by
      simpa only [Matrix.mulVecLin_apply] using hx
    exact ⟨x, hmul⟩

private lemma existsRationalSolutionOfRealSolution
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hreal : ∃ xbar : Fin n → ℝ,
      (A.map (Rat.castHom ℝ)).mulVec xbar = fun i ↦ (b i : ℝ)) :
    ∃ x : Fin n → ℚ, A.mulVec x = b := by
  classical

  by_contra hrat
  have hbNotMem : b ∉ LinearMap.range A.mulVecLin := by
    intro hb
    exact hrat ((memRangeMulVecLin_iff A b).mp hb)
  obtain ⟨f, hfb, hRangeKer⟩ := Submodule.exists_le_ker_of_notMem hbNotMem
  obtain ⟨u, hu⟩ := existsDotProductRepresentation f
  have huA : u ᵥ* A = 0 := by
    apply dotProduct_eq_zero
    intro x
    rw [← Matrix.dotProduct_mulVec, hu]
    apply LinearMap.mem_ker.mp
    apply hRangeKer
    exact ⟨x, rfl⟩
  obtain ⟨xbar, hxbar⟩ := hreal
  apply hfb
  rw [← hu b]
  have hcast : ((u ⬝ᵥ b : ℚ) : ℝ) = 0 := by
    calc
    ((u ⬝ᵥ b : ℚ) : ℝ) =
        (fun i ↦ (u i : ℝ)) ⬝ᵥ (fun i ↦ (b i : ℝ)) := by
          simpa only [Function.comp_apply] using
            RingHom.map_dotProduct (Rat.castHom ℝ) u b
    _ = (fun i ↦ (u i : ℝ)) ⬝ᵥ ((A.map (Rat.castHom ℝ)).mulVec xbar) :=
      congrArg (fun y ↦ (fun i ↦ (u i : ℝ)) ⬝ᵥ y) hxbar.symm
    _ = ((fun i ↦ (u i : ℝ)) ᵥ* (A.map (Rat.castHom ℝ))) ⬝ᵥ xbar :=
      Matrix.dotProduct_mulVec _ _ _
    _ = 0 := by
      have huACast :
          (fun i ↦ (u i : ℝ)) ᵥ* (A.map (Rat.castHom ℝ)) = 0 := by
        ext j
        calc
          ((fun i ↦ (u i : ℝ)) ᵥ* (A.map (Rat.castHom ℝ))) j =
              (((u ᵥ* A) j : ℚ) : ℝ) := by
            simpa only [Function.comp_apply] using
              (RingHom.map_vecMul (Rat.castHom ℝ) A u j).symm
          _ = 0 := by
            rw [congrFun huA j]
            norm_num
      rw [huACast, zero_dotProduct]
  have hcastZero : ((u ⬝ᵥ b : ℚ) : ℝ) = ((0 : ℚ) : ℝ) := by
    simpa using hcast
  exact Rat.cast_injective hcastZero

private lemma mulVec_extend_eq_submatrix_mulVec
    {μ ν κ R : Type*} [Fintype ν] [Fintype κ] [CommSemiring R]
    (M : Matrix μ ν R) (cols : κ ↪ ν) (y : κ → R) :
    M *ᵥ Function.extend cols y 0 = (M.submatrix id cols) *ᵥ y := by
  classical

  ext i
  simp only [Matrix.mulVec, Matrix.submatrix_apply, id_eq]
  calc
    (∑ j : ν, M i j * Function.extend cols y 0 j) =
        ∑ j ∈ Finset.univ.image cols, M i j * Function.extend cols y 0 j := by
      symm
      apply Finset.sum_subset
      · simp
      · intro j _ hjOutside
        rw [Function.extend_def, dif_neg]
        · simp
        · simpa only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] using hjOutside
    _ = ∑ j : κ, M i (cols j) * Function.extend cols y 0 (cols j) := by
      rw [Finset.sum_image]
      exact Set.injOn_of_injective cols.injective
    _ = ∑ j : κ, M i (cols j) * y j := by
      simp only [cols.injective.extend_apply]

private lemma existsInvertibleColumnSubmatrix
    {r : ℕ} {c K : Type*} [Finite c] [Field K]
    (N : Matrix (Fin r) c K) (hrows : LinearIndependent K N.row) :
    ∃ cols : Fin r ↪ c, IsUnit (N.submatrix id cols).det := by
  classical

  letI : Fintype c := Fintype.ofFinite c

  let colSpace : Submodule K (Fin r → K) := Submodule.span K (Set.range N.col)
  have hrank : N.rank = r := by simpa using hrows.rank_matrix
  have hcolFinrank : Module.finrank K colSpace = r := by
    calc
      Module.finrank K colSpace = N.rank := by
        simpa [colSpace] using (Matrix.rank_eq_finrank_span_cols (A := N)).symm
      _ = r := hrank
  have hcard : Fintype.card (Fin (Module.finrank K colSpace)) = Fintype.card (Fin r) := by
    simp [hcolFinrank]
  obtain ⟨basisCols, hbasisMem, -, hbasisLinear⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K (Set.range N.col)
  let reindex : Fin (Module.finrank K colSpace) ≃ Fin r :=
    Fintype.equivOfCardEq hcard
  let picked : Fin r → c := fun i ↦ Classical.choose (hbasisMem (reindex.symm i))
  have hpicked : ∀ i : Fin r, N.col (picked i) = basisCols (reindex.symm i) := by
    intro i
    exact Classical.choose_spec (hbasisMem (reindex.symm i))
  have hpickedLinear : LinearIndependent K (fun i : Fin r ↦ N.col (picked i)) := by
    have hreindexed : LinearIndependent K (fun i : Fin r ↦ basisCols (reindex.symm i)) :=
      (linearIndependent_equiv reindex.symm).2 hbasisLinear
    convert hreindexed using 1
    exact funext hpicked
  have hpickedInjective : Function.Injective picked := by
    intro i j hij
    apply hpickedLinear.injective
    simp [hij]
  let cols : Fin r ↪ c := ⟨picked, hpickedInjective⟩
  have hunit : IsUnit (N.submatrix id cols) := by
    apply Matrix.linearIndependent_cols_iff_isUnit.mp
    simpa [cols, Matrix.col, Matrix.submatrix_apply] using hpickedLinear
  exact ⟨cols, (N.submatrix id cols).isUnit_iff_isUnit_det.mp hunit⟩

private lemma existsInvertibleRowSubmatrix
    {m r : ℕ} {K : Type*} [Field K]
    (C : Matrix (Fin m) (Fin r) K) (hcols : LinearIndependent K C.col) :
    ∃ rows : Fin r ↪ Fin m, IsUnit (C.submatrix rows id).det := by
  classical

  have hrowsTranspose : LinearIndependent K C.transpose.row := by
    simpa [Matrix.row, Matrix.col] using hcols
  obtain ⟨rows, hrows⟩ := existsInvertibleColumnSubmatrix C.transpose hrowsTranspose
  refine ⟨rows, ?_⟩
  have htranspose : (C.transpose.submatrix id rows)ᵀ = C.submatrix rows id := by
    ext i j
    rfl
  rw [← htranspose, Matrix.det_transpose]
  exact hrows

private lemma existsRationalBasicSolution
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hreal : ∃ xbar : Fin n → ℝ,
      (A.map (Rat.castHom ℝ)).mulVec xbar = fun i ↦ (b i : ℝ)) :
    ∃ r : ℕ, ∃ rows : Fin r ↪ Fin m, ∃ cols : Fin r ↪ Fin n,
      IsUnit (A.submatrix rows cols).det ∧
        A.mulVec (Function.extend cols
          ((A.submatrix rows cols)⁻¹.mulVec (b ∘ rows)) 0) = b := by
  classical

  obtain ⟨x₀, hx₀⟩ := existsRationalSolutionOfRealSolution A b hreal
  let colSpace : Submodule ℚ (Fin m → ℚ) := Submodule.span ℚ (Set.range A.col)
  let r := Module.finrank ℚ colSpace
  obtain ⟨basisCols, hbasisMem, hbasisSpan, hbasisLinear⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range A.col)
  let picked : Fin r → Fin n := fun i ↦ Classical.choose (hbasisMem i)
  have hpicked : ∀ i : Fin r, A.col (picked i) = basisCols i := by
    intro i
    exact Classical.choose_spec (hbasisMem i)
  have hpickedLinear : LinearIndependent ℚ (fun i : Fin r ↦ A.col (picked i)) := by
    convert hbasisLinear using 1
    exact funext hpicked
  have hpickedInjective : Function.Injective picked := by
    intro i j hij
    apply hpickedLinear.injective
    simp [hij]
  let cols : Fin r ↪ Fin n := ⟨picked, hpickedInjective⟩
  let C : Matrix (Fin m) (Fin r) ℚ := A.submatrix id cols
  have hCcols : LinearIndependent ℚ C.col := by
    simpa [C, cols, Matrix.col, Matrix.submatrix_apply] using hpickedLinear
  have hCcolEq : C.col = basisCols := by
    funext i
    simpa [C, cols, Matrix.col, Matrix.submatrix_apply] using hpicked i
  have hbSpan : b ∈ Submodule.span ℚ (Set.range C.col) := by
    have hx₀Lin : A.mulVecLin x₀ = b := by
      simpa only [Matrix.mulVecLin_apply] using hx₀
    have hbRange : b ∈ LinearMap.range A.mulVecLin := ⟨x₀, hx₀Lin⟩
    have hbAspan : b ∈ Submodule.span ℚ (Set.range A.col) := by
      rwa [← Matrix.range_mulVecLin]
    have hspan : Submodule.span ℚ (Set.range C.col) =
        Submodule.span ℚ (Set.range A.col) := by
      rw [hCcolEq]
      exact hbasisSpan
    rwa [hspan]
  obtain ⟨y, hySum⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hbSpan
  have hCy : C.mulVec y = b := by

    rw [← hySum]
    ext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  obtain ⟨rows, hrows⟩ := existsInvertibleRowSubmatrix C hCcols
  let D : Matrix (Fin r) (Fin r) ℚ := A.submatrix rows cols
  have hD : IsUnit D.det := by simpa [D, C, Matrix.submatrix_submatrix] using hrows
  let z : Fin r → ℚ := D⁻¹.mulVec (b ∘ rows)
  have hDz : D.mulVec z = b ∘ rows := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec, D.mul_nonsing_inv hD, Matrix.one_mulVec]
  have hDy : D.mulVec y = b ∘ rows := by
    funext i
    simpa [D, C, Matrix.mulVec, Matrix.submatrix_apply] using congrFun hCy (rows i)
  have hyz : y = z := by
    exact (Matrix.mulVec_injective_iff_isUnit.mpr
      (D.isUnit_iff_isUnit_det.mpr hD)) (hDy.trans hDz.symm)
  have hCz : C.mulVec z = b := by
    rw [← hyz]
    exact hCy
  refine ⟨r, rows, cols, hD, ?_⟩

  rw [mulVec_extend_eq_submatrix_mulVec]
  simpa [C, D, z] using hCz

private lemma natSizeMul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by

  refine Nat.size_le.2 ?_
  calc
    a * b < 2 ^ Nat.size a * 2 ^ Nat.size b :=
      Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)
    _ = 2 ^ (Nat.size a + Nat.size b) := by rw [pow_add]

private lemma natSizePow_le (a k : ℕ) : Nat.size (a ^ k) ≤ k * Nat.size a + 1 := by

  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      calc
        Nat.size (a ^ k * a) ≤ Nat.size (a ^ k) + Nat.size a := natSizeMul_le _ _
        _ ≤ (k * Nat.size a + 1) + Nat.size a := Nat.add_le_add_right ih _
        _ = (k + 1) * Nat.size a + 1 := by
          simp [Nat.add_mul, Nat.add_assoc, Nat.add_comm]

private lemma rationalEncodingSize_le_of_eq_divInt
    (q : ℚ) (a b : ℤ) (hb : b ≠ 0) (hq : q = Rat.divInt a b) :
    EncodingSize.rational q ≤ Nat.size a.natAbs + Nat.size b.natAbs + 1 := by

  by_cases ha : a = 0
  · subst a
    have hq0 : q = 0 := hq.trans ((Rat.divInt_eq_zero hb).mpr rfl)
    have hbAbsPos : 0 < b.natAbs := Int.natAbs_pos.mpr hb
    have hbSize : 1 ≤ Nat.size b.natAbs := Nat.size_pos.mpr hbAbsPos
    rw [hq0]
    norm_num [EncodingSize.rational_eq]
    omega
  · have hnumDvd : q.num ∣ a := by
      rw [hq]
      exact Rat.num_dvd a hb
    have hdenDvd : (q.den : ℤ) ∣ b := by
      rw [hq]
      exact Rat.den_dvd a b
    have hnum : Nat.size q.num.natAbs ≤ Nat.size a.natAbs :=
      Nat.size_le_size (Int.natAbs_le_of_dvd_ne_zero hnumDvd ha)
    have hdenAbs : q.den ≤ b.natAbs := by
      simpa using Int.natAbs_le_of_dvd_ne_zero hdenDvd hb
    have hden : Nat.size q.den ≤ Nat.size b.natAbs := Nat.size_le_size hdenAbs
    simp only [EncodingSize.rational_eq]
    omega

private lemma natSizeFinsetProd_le_sum_add_one
    {α : Type*} (s : Finset α) (f : α → ℕ) :
    Nat.size (∏ i ∈ s, f i) ≤ (∑ i ∈ s, Nat.size (f i)) + 1 := by

  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha, Finset.sum_insert ha]
      have hsum : Nat.size (f a) + Nat.size (∏ i ∈ s, f i) ≤
          Nat.size (f a) + ∑ i ∈ s, Nat.size (f i) + 1 := by
        omega
      exact (natSizeMul_le (f a) (∏ i ∈ s, f i)).trans hsum

private lemma matrixDenSize_le {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ) :
    Nat.size M.den ≤ rational_matrix_encoding_size M + 1 := by

  classical
  have hDvd : M.den ∣ ∏ p : Fin k × Fin k, (M p.1 p.2).den := by
    unfold Matrix.den
    exact Finset.lcm_dvd fun p hp ↦ Finset.dvd_prod_of_mem (fun q ↦ (M q.1 q.2).den) hp
  have hProdPos : 0 < ∏ p : Fin k × Fin k, (M p.1 p.2).den :=
    Finset.prod_pos fun p _ ↦ (M p.1 p.2).den_pos
  have hDenLe : M.den ≤ ∏ p : Fin k × Fin k, (M p.1 p.2).den :=
    Nat.le_of_dvd hProdPos hDvd
  have hDenTerms :
      (∑ p : Fin k × Fin k, Nat.size (M p.1 p.2).den) ≤
        rational_matrix_encoding_size M := by
    rw [rational_matrix_encoding_size]
    simp only [EncodingSize.rationalVector_eq_sum, EncodingSize.rational_eq]
    calc
      (∑ p : Fin k × Fin k, Nat.size (M p.1 p.2).den) =
          ∑ i : Fin k, ∑ j : Fin k, Nat.size (M i j).den := by
        rw [Fintype.sum_prod_type]
      _ ≤ ∑ i : Fin k, ∑ j : Fin k,
          (Nat.size (M i j).num.natAbs + Nat.size (M i j).den + 1) := by
        have hterm : ∀ i j, Nat.size (M i j).den ≤
            Nat.size (M i j).num.natAbs + Nat.size (M i j).den + 1 := by
          intro i j
          omega
        exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
  calc
    Nat.size M.den ≤ Nat.size (∏ p : Fin k × Fin k, (M p.1 p.2).den) :=
      Nat.size_le_size hDenLe
    _ ≤ (∑ p : Fin k × Fin k, Nat.size (M p.1 p.2).den) + 1 :=
      natSizeFinsetProd_le_sum_add_one Finset.univ
        (fun p : Fin k × Fin k ↦ (M p.1 p.2).den)
    _ ≤ rational_matrix_encoding_size M + 1 := Nat.add_le_add_right hDenTerms 1

private lemma matrixNumEntryEncodingSize_le
    {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ) (i j : Fin k) :
    EncodingSize.integer (M.num i j) ≤ 2 * (rational_matrix_encoding_size M + 1) := by

  obtain ⟨c, hc⟩ := (M.den_dvd_iff.mp (dvd_refl M.den) i j)
  have hcoordinate : M.num i j = (c : ℤ) * (M i j).num := by
    apply Rat.intCast_injective
    have hdenCast : (M.den : ℚ) ≠ 0 := by exact_mod_cast M.den_ne_zero
    calc
      ((M.num i j : ℤ) : ℚ) = (M.den : ℚ) * M i j := by
        simpa [mul_comm] using (div_eq_iff hdenCast).mp (M.num_div_den i j)
      _ = ((c : ℤ) * (M i j).num : ℤ) := by
        rw [hc, Nat.cast_mul, mul_comm ((M i j).den : ℚ) (c : ℚ), mul_assoc,
          Rat.den_mul_eq_num]
        norm_cast
  have hcLe : c ≤ M.den := by
    rw [hc]
    exact Nat.le_mul_of_pos_left c (M i j).den_pos
  have hcSize : Nat.size c ≤ rational_matrix_encoding_size M + 1 :=
    (Nat.size_le_size hcLe).trans (matrixDenSize_le M)
  have hentry : EncodingSize.rational (M i j) ≤ rational_matrix_encoding_size M := by
    simp only [rational_matrix_encoding_size, EncodingSize.rationalVector_eq_sum]
    exact le_trans
      (Finset.single_le_sum (f := fun t : Fin k ↦ EncodingSize.rational (M i t))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
      (Finset.single_le_sum
        (f := fun s : Fin k ↦ ∑ t : Fin k, EncodingSize.rational (M s t))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have hproduct : Nat.size (c * (M i j).num.natAbs) ≤
      Nat.size c + Nat.size (M i j).num.natAbs := natSizeMul_le _ _

  simp only [EncodingSize.integer_eq, hcoordinate, Int.natAbs_mul, Int.natAbs_natCast]
  simp only [EncodingSize.rational_eq] at hentry
  omega

private lemma integerDetSize_le
    {k B : ℕ} (Z : Matrix (Fin k) (Fin k) ℤ)
    (hentry : ∀ i j, EncodingSize.integer (Z i j) ≤ B) :
    Nat.size Z.det.natAbs ≤ k * k + B * k + 1 := by

  have hentryAbs : ∀ i j, (Z i j).natAbs ≤ 2 ^ B := by
    intro i j
    have hsize : Nat.size (Z i j).natAbs ≤ B := by
      have hij := hentry i j
      simp only [EncodingSize.integer_eq] at hij
      omega
    have htwoPositive : 0 < 2 := by omega
    exact (Nat.lt_size_self (Z i j).natAbs).le.trans
      (Nat.pow_le_pow_right htwoPositive hsize)
  have hentryAbsInt : ∀ i j,
      (AbsoluteValue.abs (Z i j) : ℤ) ≤ ((2 ^ B : ℕ) : ℤ) := by
    intro i j
    change |Z i j| ≤ ((2 ^ B : ℕ) : ℤ)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hentryAbs i j
  have hdetInt := Matrix.det_le (A := Z)
    (abv := (AbsoluteValue.abs : AbsoluteValue ℤ ℤ))
    (x := ((2 ^ B : ℕ) : ℤ)) hentryAbsInt
  have hdet : Z.det.natAbs ≤ Nat.factorial k * (2 ^ B) ^ k := by
    have hdetCast : ((Z.det.natAbs : ℕ) : ℤ) ≤
        ((Nat.factorial k * (2 ^ B) ^ k : ℕ) : ℤ) := by
      simpa [Fintype.card_fin, nsmul_eq_mul, Int.natCast_natAbs] using hdetInt
    exact_mod_cast hdetCast
  have hdetBound : Z.det.natAbs ≤ 2 ^ (k * k + B * k) := by
    calc
      Z.det.natAbs ≤ Nat.factorial k * (2 ^ B) ^ k := hdet
      _ ≤ k ^ k * (2 ^ B) ^ k := Nat.mul_le_mul_right _ (Nat.factorial_le_pow k)
      _ ≤ (2 ^ k) ^ k * (2 ^ B) ^ k := by
        exact Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (show k ≤ 2 ^ k from Nat.lt_two_pow_self.le) k)
      _ = 2 ^ (k * k + B * k) := by rw [← pow_mul, ← pow_mul, ← pow_add]
  refine Nat.size_le.2 (hdetBound.trans_lt ?_)
  have htwoAtLeastTwo : 1 < 2 := by omega
  exact Nat.pow_lt_pow_right htwoAtLeastTwo (Nat.lt_succ_self _)

private lemma rationalDet_eq_divInt {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ) :
    M.det = Rat.divInt M.num.det ((M.den ^ k : ℕ) : ℤ) := by

  calc
    M.det = ((M.den⁻¹ : ℚ) • M.num.map (Int.castRingHom ℚ)).det :=
      congrArg Matrix.det M.inv_denom_smul_num.symm
    _ = (M.den⁻¹ : ℚ) ^ k * (M.num.map (Int.castRingHom ℚ)).det := by
      rw [Matrix.det_smul, Fintype.card_fin]
    _ = (M.den⁻¹ : ℚ) ^ k * (M.num.det : ℚ) := by
      congr 1
      exact ((Int.castRingHom ℚ).map_det M.num).symm
    _ = (M.num.det : ℚ) / (M.den ^ k : ℕ) := by
      rw [Nat.cast_pow]
      simp only [div_eq_mul_inv, inv_pow]
      rw [mul_comm]
    _ = Rat.divInt M.num.det ((M.den ^ k : ℕ) : ℤ) := by
      rw [Rat.divInt_eq_div]
      norm_cast

private lemma rationalDetEncodingSize_le {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ) :
    EncodingSize.rational M.det ≤
      k * k + 3 * (rational_matrix_encoding_size M + 1) * k + 3 := by

  let L := rational_matrix_encoding_size M
  have hnum : Nat.size M.num.det.natAbs ≤ k * k + 2 * (L + 1) * k + 1 := by
    apply integerDetSize_le M.num
    intro i j
    exact matrixNumEntryEncodingSize_le M i j
  have hden : Nat.size (M.den ^ k) ≤ k * (L + 1) + 1 := by
    exact (natSizePow_le M.den k).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left k (matrixDenSize_le M)) 1)
  have hdenNonzero : ((M.den ^ k : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast pow_ne_zero k M.den_ne_zero
  have hrepr := rationalEncodingSize_le_of_eq_divInt M.det M.num.det
    ((M.den ^ k : ℕ) : ℤ) hdenNonzero (rationalDet_eq_divInt M)
  simp only [Int.natAbs_natCast] at hrepr
  calc
    EncodingSize.rational M.det ≤
        Nat.size M.num.det.natAbs + Nat.size (M.den ^ k) + 1 := hrepr
    _ ≤ (k * k + 2 * (L + 1) * k + 1) + (k * (L + 1) + 1) + 1 := by omega
    _ = k * k + 3 * (L + 1) * k + 3 := by ring

private lemma rationalDivEncodingSize_le (a b : ℚ) (hb : b ≠ 0) :
    EncodingSize.rational (a / b) ≤
      2 * (EncodingSize.rational a + EncodingSize.rational b) := by

  have hbNum : b.num ≠ 0 := Rat.num_ne_zero.mpr hb
  have haDen : (a.den : ℤ) ≠ 0 := by
    exact_mod_cast a.den_ne_zero
  have hdenNonzero : (a.den : ℤ) * b.num ≠ 0 := mul_ne_zero haDen hbNum
  have hquotient :
      a / b = Rat.divInt (a.num * (b.den : ℤ)) ((a.den : ℤ) * b.num) := by
    calc
      a / b = Rat.divInt a.num a.den / Rat.divInt b.num b.den := by
        rw [Rat.num_divInt_den, Rat.num_divInt_den]
      _ = Rat.divInt (a.num * (b.den : ℤ)) ((a.den : ℤ) * b.num) :=
        Rat.divInt_div_divInt _ _ _ _
  have hrepr := rationalEncodingSize_le_of_eq_divInt (a / b)
    (a.num * (b.den : ℤ)) ((a.den : ℤ) * b.num) hdenNonzero hquotient
  have hnumProduct : Nat.size (a.num.natAbs * b.den) ≤
      Nat.size a.num.natAbs + Nat.size b.den := natSizeMul_le _ _
  have hdenProduct : Nat.size (a.den * b.num.natAbs) ≤
      Nat.size a.den + Nat.size b.num.natAbs := natSizeMul_le _ _
  calc
    EncodingSize.rational (a / b) ≤
        Nat.size (a.num.natAbs * b.den) +
          Nat.size (a.den * b.num.natAbs) + 1 := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hrepr
    _ ≤ (Nat.size a.num.natAbs + Nat.size b.den) +
          (Nat.size a.den + Nat.size b.num.natAbs) + 1 := by omega
    _ ≤ 2 * (EncodingSize.rational a + EncodingSize.rational b) := by
      simp only [EncodingSize.rational_eq]
      omega

private lemma matrixEntryEncodingSize_le_system
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (i : Fin m) (j : Fin n) :
    EncodingSize.rational (A i j) ≤ rational_linear_system_encoding_size A b := by

  simp only [rational_linear_system_encoding_size, rational_matrix_encoding_size,
    EncodingSize.rationalVector_eq_sum]
  exact (Finset.single_le_sum (f := fun t : Fin n ↦ EncodingSize.rational (A i t))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum
        (f := fun s : Fin m ↦ ∑ t : Fin n, EncodingSize.rational (A s t))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_right _ _))

private lemma vectorEntryEncodingSize_le_system
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m) :
    EncodingSize.rational (b i) ≤ rational_linear_system_encoding_size A b := by

  rw [rational_linear_system_encoding_size, EncodingSize.rationalVector_eq_sum]
  exact (Finset.single_le_sum (f := fun s : Fin m ↦ EncodingSize.rational (b s))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)

private lemma rationalMatrixEncodingSize_le_of_entry_le
    {k L : ℕ} (M : Matrix (Fin k) (Fin k) ℚ)
    (hentry : ∀ i j, EncodingSize.rational (M i j) ≤ L) :
    rational_matrix_encoding_size M ≤ k * k * L := by

  rw [rational_matrix_encoding_size]
  simp only [EncodingSize.rationalVector_eq_sum]
  calc
    (∑ i : Fin k, ∑ j : Fin k, EncodingSize.rational (M i j)) ≤
        ∑ _i : Fin k, ∑ _j : Fin k, L := by
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = k * k * L := by
      simp
      ring

private lemma systemWidth_le_encodingSize
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m) :
    n ≤ rational_linear_system_encoding_size A b := by

  have hrow : n ≤ EncodingSize.rationalVector (A i) := by
    rw [EncodingSize.rationalVector_eq_sum]
    calc
      n = ∑ _j : Fin n, 1 := by simp
      _ ≤ ∑ j : Fin n, EncodingSize.rational (A i j) := by
        have hentry : ∀ j, 1 ≤ EncodingSize.rational (A i j) := by
          intro j
          simp only [EncodingSize.rational_eq]
          omega
        exact Finset.sum_le_sum fun j _ ↦ hentry j
  rw [rational_linear_system_encoding_size, rational_matrix_encoding_size]
  exact hrow.trans
    ((Finset.single_le_sum (f := fun s : Fin m ↦ EncodingSize.rationalVector (A s))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_right _ _))

private lemma rationalBasicSolutionEncodingSize_le
    {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (rows : Fin r ↪ Fin m) (cols : Fin r ↪ Fin n)
    (hunit : IsUnit (A.submatrix rows cols).det)
    (hn : n ≤ rational_linear_system_encoding_size A b) :
    EncodingSize.rationalVector
      (Function.extend cols
        ((A.submatrix rows cols)⁻¹.mulVec (b ∘ rows)) 0) ≤
      40 * (rational_linear_system_encoding_size A b + 1) ^ 5 := by
  classical

  let L := rational_linear_system_encoding_size A b
  let D : Matrix (Fin r) (Fin r) ℚ := A.submatrix rows cols
  let c : Fin r → ℚ := b ∘ rows
  let z : Fin r → ℚ := D⁻¹.mulVec c
  have hrn : r ≤ n := by
    simpa using Fintype.card_le_of_injective cols cols.injective
  have hrL : r ≤ L := hrn.trans hn
  have hDentry : ∀ i j, EncodingSize.rational (D i j) ≤ L := by
    intro i j
    exact matrixEntryEncodingSize_le_system A b (rows i) (cols j)
  have hDencoding : rational_matrix_encoding_size D ≤ r * r * L :=
    rationalMatrixEncodingSize_le_of_entry_le D hDentry
  have hUpdateEntry (j i t : Fin r) :
      EncodingSize.rational ((D.updateCol j c) i t) ≤ L := by
    by_cases ht : t = j
    · subst t
      simpa [c] using vectorEntryEncodingSize_le_system A b (rows i)
    · rw [Matrix.updateCol_ne ht]
      exact hDentry i t
  have hUpdateEncoding (j : Fin r) :
      rational_matrix_encoding_size (D.updateCol j c) ≤ r * r * L :=
    rationalMatrixEncodingSize_le_of_entry_le (D.updateCol j c) (hUpdateEntry j)
  have hdetBound (M : Matrix (Fin r) (Fin r) ℚ)
      (hM : rational_matrix_encoding_size M ≤ r * r * L) :
      EncodingSize.rational M.det ≤ 10 * (L + 1) ^ 4 := by
    calc
      EncodingSize.rational M.det ≤
          r * r + 3 * (rational_matrix_encoding_size M + 1) * r + 3 :=
        rationalDetEncodingSize_le M
      _ ≤ r * r + 3 * (r * r * L + 1) * r + 3 := by gcongr
      _ ≤ L * L + 3 * (L * L * L + 1) * L + 3 := by gcongr
      _ ≤ 10 * (L + 1) ^ 4 := by nlinarith
  have hdetD : EncodingSize.rational D.det ≤ 10 * (L + 1) ^ 4 :=
    hdetBound D hDencoding
  have hcoordinate (j : Fin r) :
      EncodingSize.rational (z j) ≤ 40 * (L + 1) ^ 4 := by
    have hdetNe : D.det ≠ 0 := hunit.ne_zero
    have hcramer := congrFun (D.det_smul_inv_mulVec_eq_cramer c hunit) j
    have hz : z j = (D.updateCol j c).det / D.det := by
      apply (eq_div_iff hdetNe).2
      simpa [z, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hcramer
    rw [hz]
    calc
      EncodingSize.rational ((D.updateCol j c).det / D.det) ≤
          2 * (EncodingSize.rational (D.updateCol j c).det +
            EncodingSize.rational D.det) := rationalDivEncodingSize_le _ _ hdetNe
      _ ≤ 2 * (10 * (L + 1) ^ 4 + 10 * (L + 1) ^ 4) := by
        gcongr
        exact hdetBound (D.updateCol j c) (hUpdateEncoding j)
      _ = 40 * (L + 1) ^ 4 := by ring
  have hextended (t : Fin n) :
      EncodingSize.rational (Function.extend cols z 0 t) ≤ 40 * (L + 1) ^ 4 := by
    by_cases ht : t ∈ Set.range cols
    · obtain ⟨j, rfl⟩ := ht
      simpa only [cols.injective.extend_apply] using hcoordinate j
    · rw [Function.extend_def, dif_neg]
      · norm_num [EncodingSize.rational_eq]
        calc
          2 ≤ 40 := by omega
          _ = 40 * 1 := by omega
          _ ≤ 40 * (L + 1) ^ 4 :=
            Nat.mul_le_mul_left 40 (Nat.one_le_pow 4 (L + 1) (Nat.succ_pos L))
      · simpa only [Set.mem_range, not_exists] using ht

  rw [EncodingSize.rationalVector_eq_sum]
  calc
    (∑ t : Fin n, EncodingSize.rational
        (Function.extend cols ((A.submatrix rows cols)⁻¹.mulVec (b ∘ rows)) 0 t)) ≤
        ∑ _t : Fin n, 40 * (L + 1) ^ 4 := by
      refine Finset.sum_le_sum ?_
      intro t ht
      simpa [D, c, z] using hextended t
    _ = n * (40 * (L + 1) ^ 4) := by simp
    _ ≤ L * (40 * (L + 1) ^ 4) := Nat.mul_le_mul_right _ hn
    _ ≤ (L + 1) * (40 * (L + 1) ^ 4) :=
      Nat.mul_le_mul_right _ (Nat.le_succ L)
    _ = 40 * (L + 1) ^ 5 := by ring

private lemma square_bound :
    ∀ n : ℕ, ∀ A : Matrix (Fin n) (Fin n) ℚ, ∀ b : Fin n → ℚ,
      (∃ xbar : Fin n → ℝ, (A.map (Rat.castHom ℝ)).mulVec xbar = fun i ↦ (b i : ℝ)) →
        ∃ x : Fin n → ℚ,
          A.mulVec x = b ∧
            EncodingSize.rationalVector x ≤
              lin.eval (rational_linear_system_encoding_size A b) := by
  intro n A b hreal
  have hdimension := Nat.eq_zero_or_pos n
  have hnEncoding : n ≤ rational_linear_system_encoding_size A b := by
    rcases hdimension with hn | hm
    · subst n
      exact Nat.zero_le _
    · exact systemWidth_le_encodingSize A b ⟨0, hm⟩
  obtain ⟨r, rows, cols, hunit, hsolution⟩ :=
    existsRationalBasicSolution A b hreal
  let x : Fin n → ℚ := Function.extend cols
    ((A.submatrix rows cols)⁻¹.mulVec (b ∘ rows)) 0
  refine ⟨x, ?_, ?_⟩
  · exact hsolution
  · have hbound := rationalBasicSolutionEncodingSize_le A b rows cols hunit hnEncoding
    simpa only [x, lin, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using hbound

/- Theorem 3.38. Active rows give square subsystems. -/
private lemma polynomialNatEval_monotone (p : Polynomial ℕ) : Monotone p.eval := by

  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro c a b hab

    simp
  · intro q r hq hr a b hab

    simpa only [Polynomial.eval_add] using Nat.add_le_add (hq hab) (hr hab)
  · intro k c _ a b hab

    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab (k + 1))

private lemma rationalLinearSystemEncodingSize_le_entryBound
    {m n K : ℕ} (B : Matrix (Fin m) (Fin n) ℚ) (c : Fin m → ℚ)
    (hB : ∀ i j, EncodingSize.rational (B i j) ≤ K)
    (hc : ∀ i, EncodingSize.rational (c i) ≤ K) :
    rational_linear_system_encoding_size B c ≤ (m * n + m) * K := by

  have hmatrix : rational_matrix_encoding_size B ≤ m * n * K := by
    rw [rational_matrix_encoding_size]
    simp only [EncodingSize.rationalVector_eq_sum]
    calc
      ∑ i : Fin m, ∑ j : Fin n, EncodingSize.rational (B i j) ≤
          ∑ _i : Fin m, ∑ _j : Fin n, K := by
            exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hB i j
      _ = m * n * K := by simp [Nat.mul_assoc]
  have hvector : EncodingSize.rationalVector c ≤ m * K := by
    rw [EncodingSize.rationalVector_eq_sum]
    calc
      ∑ i : Fin m, EncodingSize.rational (c i) ≤ ∑ _i : Fin m, K := by
        exact Finset.sum_le_sum fun i _ ↦ hc i
      _ = m * K := by simp
  rw [rational_linear_system_encoding_size]
  calc
    rational_matrix_encoding_size B + EncodingSize.rationalVector c ≤
        m * n * K + m * K := Nat.add_le_add hmatrix hvector
    _ = (m * n + m) * K := by rw [Nat.add_mul]

private lemma isPointed_of_isExtremeRayOfCone
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {r : E} (hr : IsExtremeRayOfCone C r) :
    is_pointed C := by
  rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
  intro z hz
  have hedge := (isExtremeRayOfCone_iff.mp hr).isExtreme
  have hzero_ray : (0 : E) ∈ (PointedCone.hull ℝ ({r} : Set E) : Set E) := by
    exact (PointedCone.hull ℝ ({r} : Set E)).zero_mem
  have hzero_C : (0 : E) ∈ C := hedge.subset hzero_ray
  have hz_C : z ∈ C := by
    have := (mem_linealitySpace_iff.mp hz) hzero_C (1 : ℝ)
    simpa using this
  have hnegz_C : -z ∈ C := by
    have := (mem_linealitySpace_iff.mp hz) hzero_C (-1 : ℝ)
    simpa using this
  have hzero_segment : (0 : E) ∈ openSegment ℝ (-z) z := by
    simpa using (mem_openSegment_sub_add (0 : E) z)
  have hz_ray := hedge.right_mem_of_mem_openSegment hnegz_C hz_C hzero_ray hzero_segment
  have hnegz_ray := hedge.left_mem_of_mem_openSegment hnegz_C hz_C hzero_ray hzero_segment
  rcases mem_singletonRayHull_iff.mp hz_ray with ⟨a, ha, hza⟩
  rcases mem_singletonRayHull_iff.mp hnegz_ray with ⟨c, hc, hnegzc⟩
  have hr_ne : r ≠ 0 := extremeRay_ne_zero hr
  have hac : a + c = 0 := by
    have hsmul : (a + c) • r = 0 := by
      calc
        (a + c) • r = z + -z := by rw [add_smul, ← hza, ← hnegzc]
        _ = 0 := add_neg_cancel z
    exact (smul_eq_zero.mp hsmul).resolve_right hr_ne
  have ha_zero : a = 0 := by
    linarith
  simpa [ha_zero] using hza

private lemma nonempty_of_isExtremeRayOfRecessionCone
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {r : E} (hr : IsExtremeRayOfCone (recessionCone P) r) :
    P.Nonempty := by
  by_contra hP
  have hr_lineality : r ∈ linealitySpace (recessionCone P) := by
    rw [mem_linealitySpace_iff]
    intro z hz a
    rw [mem_recessionCone_iff]
    intro x hx
    exact False.elim (hP ⟨x, hx⟩)
  have hr_zero :=
    (is_pointed_iff_eq_zero_of_mem_linealitySpace.mp
      (isPointed_of_isExtremeRayOfCone hr)) r hr_lineality
  exact extremeRay_ne_zero hr hr_zero

private lemma linearIndependent_finCons_of_dotProduct_ne_zero
    {k : ℕ} {rows : Fin k → Fin (k + 1) → ℝ} {u x : Fin (k + 1) → ℝ}
    (hrows : LinearIndependent ℝ rows)
    (hrows_zero : ∀ i, rows i ⬝ᵥ x = 0)
    (hu : u ⬝ᵥ x ≠ 0) :
    LinearIndependent ℝ (Fin.cons u rows) := by
  refine hrows.finCons ?_
  intro hu_span
  have hu_zero : u ⬝ᵥ x = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu_span
    · intro y hy
      rcases hy with ⟨i, rfl⟩
      exact hrows_zero i
    · simp
    · intro y z _ _ hy hz
      simp [add_dotProduct, hy, hz]
    · intro a y _ hy
      simp [smul_dotProduct, hy]
  exact hu hu_zero

private lemma vertex_size
    : ∀ {m n : ℕ}
          (A : Matrix (Fin m) (Fin n) ℚ)
          (b : Fin m → ℚ)
          (L : ℕ)
          (_hA : ∀ i j, EncodingSize.rational (A i j) ≤ L)
          (_hb : ∀ i : Fin m, EncodingSize.rational (b i) ≤ L)
          (x : Fin n → ℝ),
          x ∈ (rational_matrix_polyhedron A b).extremePoints ℝ →
            ∃ v : Fin n → ℚ,
              x = (fun k ↦ (v k : ℝ)) ∧
                EncodingSize.rationalVector v ≤ vr.eval (n + L) := by
  let p := lin
  have hp := square_bound

  intro m n A b L hA hb x hx

  have hx_mem : x ∈ rational_matrix_polyhedron A b :=
    (mem_extremePoints_iff_left.mp hx).1
  obtain ⟨I, hI_active, hI_independent⟩ :=
    (mem_extremePoints_iff_exists_active_linearlyIndependent_rows
      (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) hx_mem).mp hx
  let B : Matrix (Fin n) (Fin n) ℚ := fun i j ↦ A (I i) j
  let c : Fin n → ℚ := fun i ↦ b (I i)
  have hx_system : (B.map (Rat.castHom ℝ)).mulVec x = fun i ↦ (c i : ℝ) := by
    funext i
    simpa [B, c, Matrix.mulVec] using hI_active i
  obtain ⟨v, hv_system, hv_size⟩ := hp n B c ⟨x, hx_system⟩
  have hB_independent : LinearIndependent ℝ (B.map (Rat.castHom ℝ)).row := by
    simpa [B, Matrix.row] using hI_independent
  have hB_injective : Function.Injective (B.map (Rat.castHom ℝ)).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      (Matrix.linearIndependent_rows_iff_isUnit.mp hB_independent)
  have hv_system_real :
      (B.map (Rat.castHom ℝ)).mulVec (fun j ↦ (v j : ℝ)) = fun i ↦ (c i : ℝ) := by
    funext i
    calc
      ((B.map (Rat.castHom ℝ)).mulVec (fun j ↦ (v j : ℝ))) i =
          ((B.mulVec v) i : ℝ) := (RingHom.map_mulVec (Rat.castHom ℝ) B v i).symm
      _ = (c i : ℝ) := by rw [hv_system]
  have hx_eq : x = fun j ↦ (v j : ℝ) :=
    hB_injective (hx_system.trans hv_system_real.symm)

  have hsystem_size : rational_linear_system_encoding_size B c ≤ (n + L + 3) ^ 3 := by
    have hB_entries : ∀ i j, EncodingSize.rational (B i j) ≤ L := by
      intro i j
      simpa [B] using hA (I i) j
    have hc_entries : ∀ i, EncodingSize.rational (c i) ≤ L := by
      intro i
      simpa [c] using hb (I i)
    have hentries : rational_linear_system_encoding_size B c ≤ (n * n + n) * L :=
      rationalLinearSystemEncodingSize_le_entryBound B c hB_entries hc_entries
    have hn : n ≤ n + L + 3 := by omega
    have hn1 : n + 1 ≤ n + L + 3 := by omega
    have hL : L ≤ n + L + 3 := by omega
    calc
      rational_linear_system_encoding_size B c ≤ (n * n + n) * L := hentries
      _ = n * (n + 1) * L := by ring
      _ ≤ (n + L + 3) * (n + L + 3) * (n + L + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul hn hn1) hL
      _ = (n + L + 3) ^ 3 := by ring
  refine ⟨v, hx_eq, hv_size.trans ?_⟩
  calc
    p.eval (rational_linear_system_encoding_size B c) ≤ p.eval ((n + L + 3) ^ 3) :=
      polynomialNatEval_monotone p hsystem_size
    _ = (p.comp ((Polynomial.X + 3) ^ 3)).eval (n + L) := by
      simp [Polynomial.eval_comp]

private lemma ray_size
    : ∀ {m n : ℕ}
          (A : Matrix (Fin m) (Fin n) ℚ)
          (b : Fin m → ℚ)
          (L : ℕ)
          (_hA : ∀ i j, EncodingSize.rational (A i j) ≤ L)
          (_hb : ∀ i : Fin m, EncodingSize.rational (b i) ≤ L)
          (r : Fin n → ℝ),
          IsExtremeRayOfPolyhedron (rational_matrix_polyhedron A b) r →
            ∃ t : ℝ, 0 < t ∧
              ∃ r' : Fin n → ℚ,
                (fun k ↦ (r' k : ℝ)) = t • r ∧
                  EncodingSize.rationalVector r' ≤ vr.eval (n + L) := by
  classical
  let p := lin
  have hp := square_bound

  intro m n A b L hA _hb r hr

  have hP_nonempty : (rational_matrix_polyhedron A b).Nonempty :=
    nonempty_of_isExtremeRayOfRecessionCone (isExtremeRayOfPolyhedron_iff.mp hr)
  have hrecession :
      recessionCone (rational_matrix_polyhedron A b) =
        matrix_polyhedral_cone (A.map (Rat.castHom ℝ)) := by
    simpa [rational_matrix_polyhedron, matrix_polyhedral_cone] using
      polyhedron_recessionCone_eq_homogeneous_solution_set
        (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) hP_nonempty
  have hr_cone : IsExtremeRayOfCone (matrix_polyhedral_cone (A.map (Rat.castHom ℝ))) r := by
    rw [← hrecession]
    exact isExtremeRayOfPolyhedron_iff.mp hr
  have hr_ne : r ≠ 0 := extremeRay_ne_zero hr_cone
  have hr_mem : r ∈ matrix_polyhedral_cone (A.map (Rat.castHom ℝ)) := by
    have hr_generator : r ∈ ({r} : Set (Fin n → ℝ)) := Set.mem_singleton r
    have hr_ray :
        r ∈ (PointedCone.hull ℝ ({r} : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
      PointedCone.subset_hull hr_generator
    exact (isExtremeRayOfCone_iff.mp hr_cone).isExtreme.subset
      hr_ray
  have hcone_pointed : is_pointed (matrix_polyhedral_cone (A.map (Rat.castHom ℝ))) :=
    isPointed_of_isExtremeRayOfCone hr_cone
  obtain ⟨I, hI_active, hI_independent⟩ :=
    (matrix_polyhedral_cone_extreme_ray_iff_exists_active_linearlyIndependent_rows
      (A.map (Rat.castHom ℝ)) hcone_pointed hr_mem hr_ne).mp hr_cone
  cases n with
  | zero =>
      exact (hr_ne (Subsingleton.elim r 0)).elim
  | succ k =>
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hr_ne
      have hj_ne : r j ≠ 0 := hj
      let ε : ℚ := if 0 < r j then 1 else -1
      let t : ℝ := if 0 < r j then (r j)⁻¹ else -(r j)⁻¹
      have ht_pos : 0 < t := by
        by_cases hj_pos : 0 < r j
        · simp only [t, if_pos hj_pos]
          exact inv_pos.mpr hj_pos
        · have hj_neg : r j < 0 := lt_of_le_of_ne (le_of_not_gt hj_pos) hj_ne
          simpa [t, hj_pos] using neg_pos.mpr (inv_neg''.mpr hj_neg)
      have ht_coord : t * r j = (ε : ℝ) := by
        by_cases hj_pos : 0 < r j
        · simp [t, ε, hj_pos, hj_ne]
        · simp [t, ε, hj_pos, hj_ne]
      let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
        Fin.cons (Pi.single j 1) (fun i l ↦ A (I i) l)
      let c : Fin (k + 1) → ℚ := Fin.cons ε (fun _ ↦ 0)
      have hhead_dot : (Pi.single j (1 : ℝ)) ⬝ᵥ r = r j := by
        rw [dotProduct, Finset.sum_eq_single j]
        · simp
        · intro l _ hlj
          simp [hlj]
        · simp
      have htail_zero :
          ∀ i : Fin k, (fun l ↦ (A (I i) l : ℝ)) ⬝ᵥ r = 0 := by
        intro i
        simpa [Matrix.mulVec] using hI_active i
      have hhead_ne : (Pi.single j (1 : ℝ)) ⬝ᵥ r ≠ 0 := by
        rw [hhead_dot]
        exact hj_ne
      have hreal_rows_independent :
          LinearIndependent ℝ
            (Fin.cons (Pi.single j (1 : ℝ)) (fun i l ↦ (A (I i) l : ℝ))) := by
        exact linearIndependent_finCons_of_dotProduct_ne_zero hI_independent htail_zero
          hhead_ne
      have hB_cast :
          B.map (Rat.castHom ℝ) =
            Fin.cons (Pi.single j (1 : ℝ)) (fun i l ↦ (A (I i) l : ℝ)) := by
        ext i l
        refine Fin.cases ?_ (fun _ ↦ ?_) i
        · by_cases hlj : l = j
          · simp [B, hlj]
          · simp [B, hlj]
        · simp [B]
      have hB_independent : LinearIndependent ℝ (B.map (Rat.castHom ℝ)).row := by
        rw [hB_cast]
        exact hreal_rows_independent
      have hB_zero : (B.map (Rat.castHom ℝ)) 0 = Pi.single j (1 : ℝ) := by
        simpa using congrFun hB_cast 0
      have hB_succ :
          ∀ i : Fin k, (B.map (Rat.castHom ℝ)) i.succ = fun l ↦ (A (I i) l : ℝ) := by
        intro i
        simpa using congrFun hB_cast i.succ
      have hB_injective : Function.Injective (B.map (Rat.castHom ℝ)).mulVec :=
        Matrix.mulVec_injective_iff_isUnit.mpr
          (Matrix.linearIndependent_rows_iff_isUnit.mp hB_independent)
      have hscaled_system :
          (B.map (Rat.castHom ℝ)).mulVec (t • r) = fun i ↦ (c i : ℝ) := by
        funext i
        refine Fin.cases ?_ (fun i ↦ ?_) i
        · rw [Matrix.mulVec, hB_zero]
          simp only [dotProduct_smul, smul_eq_mul]
          rw [hhead_dot, ht_coord]
          simp [c]
        · rw [Matrix.mulVec, hB_succ]
          simp only [dotProduct_smul, smul_eq_mul]
          rw [htail_zero]
          simp [c]
      obtain ⟨r', hr'_system, hr'_size⟩ := hp (k + 1) B c ⟨t • r, hscaled_system⟩
      have hr'_system_real :
          (B.map (Rat.castHom ℝ)).mulVec (fun l ↦ (r' l : ℝ)) = fun i ↦ (c i : ℝ) := by
        funext i
        calc
          ((B.map (Rat.castHom ℝ)).mulVec (fun l ↦ (r' l : ℝ))) i =
              ((B.mulVec r') i : ℝ) :=
                (RingHom.map_mulVec (Rat.castHom ℝ) B r' i).symm
          _ = (c i : ℝ) := by rw [hr'_system]
      have hr'_eq : (fun l ↦ (r' l : ℝ)) = t • r :=
        hB_injective (hr'_system_real.trans hscaled_system.symm)

      have hB_entries :
          ∀ i l, EncodingSize.rational (B i l) ≤ L + 3 := by
        have hL_le : L ≤ L + 3 := by omega
        intro i l
        refine Fin.cases ?_ (fun i ↦ ?_) i
        · dsimp [B]
          by_cases hlj : l = j
          · simp [hlj, EncodingSize.rational_eq]
          · simp [hlj, EncodingSize.rational_eq]
        · exact (hA (I i) l).trans hL_le
      have hc_entries : ∀ i, EncodingSize.rational (c i) ≤ L + 3 := by
        intro i
        refine Fin.cases ?_ (fun _ ↦ ?_) i
        · dsimp [c, ε]
          split_ifs <;> norm_num [EncodingSize.rational_eq]
        · norm_num [c, EncodingSize.rational_eq]
      have hsystem_size :
          rational_linear_system_encoding_size B c ≤ (k + 1 + L + 3) ^ 3 := by
        have hentries :
            rational_linear_system_encoding_size B c ≤
              ((k + 1) * (k + 1) + (k + 1)) * (L + 3) :=
          rationalLinearSystemEncodingSize_le_entryBound B c hB_entries hc_entries
        have hn : k + 1 ≤ k + 1 + L + 3 := by omega
        have hn1 : k + 1 + 1 ≤ k + 1 + L + 3 := by omega
        have hL : L + 3 ≤ k + 1 + L + 3 := by omega
        calc
          rational_linear_system_encoding_size B c ≤
              ((k + 1) * (k + 1) + (k + 1)) * (L + 3) := hentries
          _ = (k + 1) * (k + 1 + 1) * (L + 3) := by ring
          _ ≤ (k + 1 + L + 3) * (k + 1 + L + 3) * (k + 1 + L + 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul hn hn1) hL
          _ = (k + 1 + L + 3) ^ 3 := by ring
      refine ⟨t, ht_pos, r', hr'_eq, hr'_size.trans ?_⟩
      calc
        p.eval (rational_linear_system_encoding_size B c) ≤
            p.eval ((k + 1 + L + 3) ^ 3) := polynomialNatEval_monotone p hsystem_size
        _ = (p.comp ((Polynomial.X + 3) ^ 3)).eval (k + 1 + L) := by
          simp [Polynomial.eval_comp]

/- Lemma 4.35. Restrict the estimate to the integral block. -/
section
variable {m n p : ℕ}

private def nonnegativeMixedFlatMatrix
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ) :
    Matrix (Fin (m + (n + p))) (Fin (n + p)) ℚ :=
  fun i ↦ Fin.addCases
    (fun k ↦ Fin.append (A k) (G k))
    (fun k j ↦ if j = k then -1 else 0)
    i

private def nonnegativeMixedFlatRhs
    (b : Fin m → ℚ) : Fin (m + (n + p)) → ℚ :=
  Fin.addCases b (fun _ ↦ 0)

private lemma memNonnegativeMixedFlatPolyhedron_iff
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℚ}
    {u : Fin (n + p) → ℝ} :
    u ∈ rational_matrix_polyhedron (nonnegativeMixedFlatMatrix A G)
        (nonnegativeMixedFlatRhs b) ↔
      (Fin.appendEquiv n p).symm u ∈ nonnegative_rational_mixed_polyhedron A G b := by
  rw [mem_rational_matrix_polyhedron]
  constructor
  · intro hu
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hi := hu (Fin.castAdd (n + p) i)
      simpa [nonnegativeMixedFlatMatrix, nonnegativeMixedFlatRhs, Matrix.mulVec,
        dotProduct, Fin.sum_univ_add, Fin.appendEquiv] using hi
    · intro j
      have hj := hu (Fin.natAdd m (Fin.castAdd p j))
      have hsum :
          ∑ k : Fin (n + p),
              (((if k = Fin.castAdd p j then (-1 : ℚ) else 0 : ℚ) : ℝ) * u k) =
            -u (Fin.castAdd p j) := by
        rw [Finset.sum_eq_single (Fin.castAdd p j)]
        · simp
        · intro k _ hk
          simp [hk]
        · simp
      have hj' : -u (Fin.castAdd p j) ≤ 0 := by
        simpa [nonnegativeMixedFlatMatrix, nonnegativeMixedFlatRhs, Matrix.mulVec,
          dotProduct, Fin.appendEquiv, hsum] using hj
      exact neg_nonpos.mp hj'
    · intro j
      have hj := hu (Fin.natAdd m (Fin.natAdd n j))
      have hsum :
          ∑ k : Fin (n + p),
              (((if k = Fin.natAdd n j then (-1 : ℚ) else 0 : ℚ) : ℝ) * u k) =
            -u (Fin.natAdd n j) := by
        rw [Finset.sum_eq_single (Fin.natAdd n j)]
        · simp
        · intro k _ hk
          simp [hk]
        · simp
      have hj' : -u (Fin.natAdd n j) ≤ 0 := by
        simpa [nonnegativeMixedFlatMatrix, nonnegativeMixedFlatRhs, Matrix.mulVec,
          dotProduct, Fin.appendEquiv, hsum] using hj
      exact neg_nonpos.mp hj'
  · rintro ⟨hmain, hx, hy⟩
    intro row
    refine Fin.addCases ?_ ?_ row
    · intro i
      simpa [nonnegativeMixedFlatMatrix, nonnegativeMixedFlatRhs, Matrix.mulVec,
        dotProduct, Fin.sum_univ_add, Fin.appendEquiv] using hmain i
    · intro k
      have hk : 0 ≤ u k := by
        refine Fin.addCases ?_ ?_ k
        · intro j
          simpa [Fin.appendEquiv] using hx j
        · intro j
          simpa [Fin.appendEquiv] using hy j
      have hsum :
          ∑ j : Fin (n + p),
              (((if j = k then (-1 : ℚ) else 0 : ℚ) : ℝ) * u j) = -u k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hj
          simp [hj]
        · simp
      simpa [nonnegativeMixedFlatMatrix, nonnegativeMixedFlatRhs, Matrix.mulVec,
        dotProduct, hsum] using (neg_nonpos.mpr hk)

private lemma nonnegativeMixedFlatMatrix_encoding_le
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {L : ℕ}
    (hA : ∀ i j, EncodingSize.rational (A i j) ≤ L)
    (hG : ∀ i j, EncodingSize.rational (G i j) ≤ L) :
    ∀ i j, EncodingSize.rational (nonnegativeMixedFlatMatrix A G i j) ≤ L + 3 := by
  intro i j
  refine Fin.addCases ?_ ?_ i
  · intro k
    refine Fin.addCases ?_ ?_ j
    · intro l
      simpa [nonnegativeMixedFlatMatrix] using
        (hA k l).trans (Nat.le_add_right L 3)
    · intro l
      simpa [nonnegativeMixedFlatMatrix] using
        (hG k l).trans (Nat.le_add_right L 3)
  · intro k
    by_cases hjk : j = k
    · simp [nonnegativeMixedFlatMatrix, hjk, EncodingSize.rational_eq]
    · simp [nonnegativeMixedFlatMatrix, hjk, EncodingSize.rational_eq]

private lemma nonnegativeMixedFlatRhs_encoding_le
    {b : Fin m → ℚ} {n p L : ℕ}
    (hb : ∀ i, EncodingSize.rational (b i) ≤ L) :
    ∀ i, EncodingSize.rational (nonnegativeMixedFlatRhs (n := n) (p := p) b i) ≤ L + 3 := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro k
    simpa [nonnegativeMixedFlatRhs] using
      (hb k).trans (Nat.le_add_right L 3)
  · intro k
    simp [nonnegativeMixedFlatRhs, EncodingSize.rational_eq]

private lemma rationalMatrixPolyhedron_convex
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    Convex ℝ (rational_matrix_polyhedron A b) := by
  intro x hx y hy a c ha hc hac i
  calc
    ((A.map (Rat.castHom ℝ)) *ᵥ (a • x + c • y)) i =
        a * ((A.map (Rat.castHom ℝ)) *ᵥ x) i +
          c * ((A.map (Rat.castHom ℝ)) *ᵥ y) i := by
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        ∑ j, (A i j : ℝ) * (a * x j + c * y j) =
            ∑ j, (a * ((A i j : ℝ) * x j) + c * ((A i j : ℝ) * y j)) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          ring
        _ = a * ∑ j, (A i j : ℝ) * x j + c * ∑ j, (A i j : ℝ) * y j := by
          simp [Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ a * (b i : ℝ) + c * (b i : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
        (mul_le_mul_of_nonneg_left (hy i) hc)
    _ = (b i : ℝ) := by rw [← add_mul, hac, one_mul]

private lemma isPointed_of_nonempty_of_nonnegative
    {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP_nonempty : P.Nonempty)
    (hP_nonnegative : ∀ u ∈ P, 0 ≤ u) :
    is_pointed P := by
  rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
  intro r hr
  rcases hP_nonempty with ⟨u, hu⟩
  funext i
  by_contra hri
  have hri' : r i ≠ 0 := by simpa using hri
  have htranslated :=
    (mem_linealitySpace_iff.mp hr) hu (-((u i + 1) / r i))
  have hnonnegative := hP_nonnegative _ htranslated i
  have hcoord :
      (u + (-((u i + 1) / r i)) • r) i = -1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hri']
    ring
  rw [hcoord] at hnonnegative
  norm_num at hnonnegative

private lemma rationalVectorCommonDenominator_pos
    {d : ℕ} (v : Fin d → ℚ) :
    0 < rational_vector_common_denominator v := by

  have hden :
      ∀ i ∈ (Finset.univ : Finset (Fin d)), (v i).den ≠ 0 := by
    intro i _
    exact Nat.ne_of_gt (Rat.den_pos (v i))
  have hne : rational_vector_common_denominator v ≠ 0 := by
    rw [rational_vector_common_denominator]
    exact Finset.lcm_ne_zero_iff.mpr hden
  exact Nat.pos_of_ne_zero hne

private lemma commonDenominatorScaledVector_eq_smul_real
    {d : ℕ} (v : Fin d → ℚ) :
    (fun i ↦ (common_denominator_scaled_vector v i : ℝ)) =
      (rational_vector_common_denominator v : ℝ) • (fun i ↦ (v i : ℝ)) := by

  ext i
  have hi := congrFun (common_denominator_scaled_vector_eq_smul v) i
  have hi' := congrArg (Rat.castHom ℝ) hi
  simpa only [map_intCast, map_mul, map_natCast, Pi.smul_apply, smul_eq_mul] using hi'

private lemma recessionDirection_nonnegative_of_nonnegative
    {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP_nonempty : P.Nonempty)
    (hP_nonnegative : ∀ u ∈ P, 0 ≤ u)
    {r : Fin d → ℝ} (hr : r ∈ recessionCone P) :
    0 ≤ r := by

  rcases hP_nonempty with ⟨u, hu⟩
  intro i
  by_contra hri
  have hri_neg : r i < 0 := lt_of_not_ge hri
  let a : ℝ := (u i + 1) / (-r i)
  have ha : 0 ≤ a := by
    dsimp [a]
    have hui : 0 ≤ u i := hP_nonnegative u hu i
    have hnum : 0 ≤ u i + 1 := by linarith
    exact div_nonneg hnum (neg_nonneg.mpr hri_neg.le)
  have htranslated := (mem_recessionCone_iff.mp hr) hu a ha
  have hcoordinate := hP_nonnegative _ htranslated i
  have hri_ne : r i ≠ 0 := ne_of_lt hri_neg
  have hcoord : (u + a • r) i = -1 := by
    dsimp [a]
    change u i + ((u i + 1) / (-r i)) * r i = -1
    field_simp [hri_ne]
    ring
  rw [hcoord] at hcoordinate
  norm_num at hcoordinate

private lemma sub_scaledRay_mem_of_decomposition
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {u v : E} {q : ℕ}
    (r : Fin q → E) (c : Fin q → ℝ)
    (hv : v ∈ P)
    (hr : ∀ j, r j ∈ recessionCone P)
    (hc : ∀ j, 0 ≤ c j)
    (hu : u = v + ∑ j, c j • r j)
    (j : Fin q) {t : ℝ} (htc : t ≤ c j) :
    u - t • r j ∈ P := by

  have htail :
      ∑ k ∈ (Finset.univ.erase j), c k • r k ∈ recessionCone P := by
    change ∑ k ∈ (Finset.univ.erase j), c k • r k ∈ recessionPointedCone ℝ P
    exact Submodule.sum_mem _ fun k _ ↦ smul_mem_recessionCone (hr k) (hc k)
  have hhead : (c j - t) • r j ∈ recessionCone P :=
    smul_mem_recessionCone (hr j) (sub_nonneg.mpr htc)
  have hdirection :
      (c j - t) • r j + ∑ k ∈ (Finset.univ.erase j), c k • r k ∈
        recessionCone P := by
    change (c j - t) • r j + ∑ k ∈ (Finset.univ.erase j), c k • r k ∈
      recessionPointedCone ℝ P
    exact add_mem hhead htail
  have htranslated := (mem_recessionCone_iff.mp hdirection) hv 1 zero_le_one
  have hsum :
      ∑ k, c k • r k = c j • r j + ∑ k ∈ (Finset.univ.erase j), c k • r k := by
    rw [add_comm]
    exact (Finset.sum_erase_add Finset.univ (fun k ↦ c k • r k) (Finset.mem_univ j)).symm
  have heq : u - t • r j =
      v + ((c j - t) • r j + ∑ k ∈ (Finset.univ.erase j), c k • r k) := by
    rw [hu, hsum]
    module
  rw [heq]
  simpa only [one_smul] using htranslated

private lemma abs_ratCast_lt_twoPow_encoding (q : ℚ) :
    |(q : ℝ)| < (2 : ℝ) ^ EncodingSize.rational q := by

  have hden : (1 : ℝ) ≤ (q.den : ℝ) := by
    exact_mod_cast q.den_pos
  have hnum :
      ((q.num.natAbs : ℕ) : ℝ) < (2 : ℝ) ^ Nat.size q.num.natAbs := by
    exact_mod_cast Nat.lt_size_self q.num.natAbs
  have hquotient :
      ((q.num.natAbs : ℕ) : ℝ) / (q.den : ℝ) ≤
        (q.num.natAbs : ℕ) := by
    exact div_le_self (Nat.cast_nonneg q.num.natAbs) hden
  have hpow :
      (2 : ℝ) ^ Nat.size q.num.natAbs ≤
        (2 : ℝ) ^ EncodingSize.rational q := by
    apply pow_le_pow_right₀ (by norm_num)
    simp only [EncodingSize.rational_eq]
    omega
  rw [Rat.cast_def, abs_div]
  have hnumAbs : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
    rw [← Int.cast_abs]
    simp
  rw [hnumAbs, abs_of_nonneg (Nat.cast_nonneg q.den)]
  exact lt_of_le_of_lt hquotient (lt_of_lt_of_le hnum hpow)

private lemma integerEncoding_le_of_lt_twoPow_add_mul
    (z V q R : ℕ)
    (hz : z < 2 ^ V + q * 2 ^ R) :
    Nat.size z + 1 ≤ V + q + R + 4 := by

  have hq : q < 2 ^ (q + 1) := by
    exact lt_of_lt_of_le q.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right q 1))
  have hleft : 2 ^ V ≤ 2 ^ (V + q + R + 2) := by
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hright : q * 2 ^ R < 2 ^ (V + q + R + 2) := by
    calc
      q * 2 ^ R < 2 ^ (q + 1) * 2 ^ R := Nat.mul_lt_mul_of_pos_right hq (by positivity)
      _ = 2 ^ (q + 1 + R) := by rw [← pow_add]
      _ ≤ 2 ^ (V + q + R + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
  have hzpow : z < 2 ^ (V + q + R + 3) := by
    calc
      z < 2 ^ V + q * 2 ^ R := hz
      _ < 2 ^ (V + q + R + 2) + 2 ^ (V + q + R + 2) :=
        Nat.add_lt_add_of_le_of_lt hleft hright
      _ = 2 ^ (V + q + R + 3) := by rw [← two_mul, ← pow_succ']
  have hsize : Nat.size z ≤ V + q + R + 3 := Nat.size_le.mpr hzpow
  omega

private lemma mixedPointFlattening_isLinearMap :
    IsLinearMap ℝ (Fin.appendEquiv (α := ℝ) n p) := by
  constructor
  · intro x y
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [Fin.appendEquiv]
    · intro j
      simp [Fin.appendEquiv]
  · intro a x
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [Fin.appendEquiv]
    · intro j
      simp [Fin.appendEquiv]

private abbrev mixedPointFlattening (n p : ℕ) :
    MixedRealPoint n p ≃ₗ[ℝ] (Fin (n + p) → ℝ) :=
  (Fin.appendEquiv n p).toLinearEquiv mixedPointFlattening_isLinearMap

private lemma mixedPointFlattening_apply (xy : MixedRealPoint n p) :
    mixedPointFlattening n p xy = Fin.appendEquiv n p xy := by
  rfl

private lemma mem_image_nonnegativeMixedIntegerPoints_iff
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℚ} {u : Fin (n + p) → ℝ} :
    u ∈ mixedPointFlattening n p '' nonnegative_rational_mixed_integer_points A G b ↔
      u ∈ rational_matrix_polyhedron (nonnegativeMixedFlatMatrix A G)
          (nonnegativeMixedFlatRhs b) ∧
        (fun i : Fin n ↦ u (Fin.castAdd p i)) ∈ integerVectors n := by
  constructor
  · rintro ⟨xy, hxy, rfl⟩
    have hparts := mem_mixed_integer_points_iff.mp hxy
    constructor
    · rw [memNonnegativeMixedFlatPolyhedron_iff]
      simpa [mixedPointFlattening_apply] using hparts.1
    · rw [mem_mixed_integer_lattice_iff] at hparts
      simpa [mixedPointFlattening_apply, Fin.appendEquiv, Function.comp_def] using hparts.2
  · rintro ⟨huP, huInt⟩
    let xy : MixedRealPoint n p := (Fin.appendEquiv n p).symm u
    have hxyP : xy ∈ nonnegative_rational_mixed_polyhedron A G b := by
      exact memNonnegativeMixedFlatPolyhedron_iff.mp huP
    have hxyInt : xy ∈ mixed_integer_lattice n p := by
      rw [mem_mixed_integer_lattice_iff]
      simpa [xy, Fin.appendEquiv, Function.comp_def] using huInt
    refine ⟨xy, mem_mixed_integer_points_iff.mpr ⟨hxyP, hxyInt⟩, ?_⟩
    funext k
    refine Fin.addCases ?_ ?_ k
    · intro i
      simp [xy, mixedPointFlattening_apply, Fin.appendEquiv]
    · intro j
      simp [xy, mixedPointFlattening_apply, Fin.appendEquiv]

private lemma LinearEquiv.map_mem_extremePoints
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) {P : Set E} {x : E}
    (hx : x ∈ P.extremePoints ℝ) :
    e x ∈ (e '' P).extremePoints ℝ := by
  rw [← image_extremePoints e P]
  exact ⟨x, hx, rfl⟩

private lemma block_size :
      ∀ {m n p : ℕ}
        (A : Matrix (Fin m) (Fin n) ℚ)
        (G : Matrix (Fin m) (Fin p) ℚ)
        (b : Fin m → ℚ)
        (L : ℕ)
        (hA : ∀ i j, EncodingSize.rational (A i j) ≤ L)
        (hG : ∀ i j, EncodingSize.rational (G i j) ≤ L)
        (hb : ∀ i, EncodingSize.rational (b i) ≤ L)
        (xy : MixedRealPoint n p)
        (hxy : xy ∈
          (convexHull ℝ (nonnegative_rational_mixed_integer_points A G b)).extremePoints ℝ)
        (x : Fin n → ℤ)
        (hx : xy.1 = fun i ↦ (x i : ℝ)),
        EncodingSize.integerVector x ≤ blockBound (n + p + L) := by
  classical
  intro m n p A G b L hA hG hb xy hxy x hx
  let P : Set (Fin (n + p) → ℝ) :=
    rational_matrix_polyhedron (nonnegativeMixedFlatMatrix A G) (nonnegativeMixedFlatRhs b)
  let u : Fin (n + p) → ℝ := mixedPointFlattening n p xy
  let T : ℕ := n + p + L
  let V : ℕ := vr.eval (T + 3)
  let R : ℕ := vr.eval (T + 3)
  have hflatA :
      ∀ i j, EncodingSize.rational (nonnegativeMixedFlatMatrix A G i j) ≤ L + 3 :=
    nonnegativeMixedFlatMatrix_encoding_le hA hG
  have hflatb :
      ∀ i, EncodingSize.rational (nonnegativeMixedFlatRhs b i) ≤ L + 3 :=
    nonnegativeMixedFlatRhs_encoding_le (n := n) (p := p) hb
  have hxyMem : xy ∈ nonnegative_rational_mixed_integer_points A G b :=
    extremePoints_convexHull_subset hxy
  have huImage :
      u ∈ mixedPointFlattening n p '' nonnegative_rational_mixed_integer_points A G b :=
    ⟨xy, hxyMem, rfl⟩
  have huSpec := mem_image_nonnegativeMixedIntegerPoints_iff.mp huImage
  have huP : u ∈ P := huSpec.1
  have huInt : (fun i : Fin n ↦ u (Fin.castAdd p i)) ∈ integerVectors n := huSpec.2
  have hP_nonempty : P.Nonempty := ⟨u, huP⟩
  have hP_nonnegative : ∀ w ∈ P, 0 ≤ w := by
    intro w hw
    have hw' := memNonnegativeMixedFlatPolyhedron_iff.mp hw
    intro k
    refine Fin.addCases ?_ ?_ k
    · intro i
      simpa [Fin.appendEquiv] using hw'.2.1 i
    · intro j
      simpa [Fin.appendEquiv] using hw'.2.2 j
  have hP_polyhedron : is_polyhedron P := by
    exact ⟨m + (n + p), (nonnegativeMixedFlatMatrix A G).map (Rat.castHom ℝ),
      fun i ↦ (nonnegativeMixedFlatRhs b i : ℝ), rfl⟩
  have hP_pointed : is_pointed P :=
    isPointed_of_nonempty_of_nonnegative hP_nonempty hP_nonnegative
  have huExtreme :
      u ∈
        (convexHull ℝ
          (mixedPointFlattening n p ''
            nonnegative_rational_mixed_integer_points A G b)).extremePoints ℝ := by
    have himage := LinearEquiv.map_mem_extremePoints (mixedPointFlattening n p) hxy
    have hconv :
        mixedPointFlattening n p ''
            convexHull ℝ (nonnegative_rational_mixed_integer_points A G b) =
          convexHull ℝ
            (mixedPointFlattening n p '' nonnegative_rational_mixed_integer_points A G b) := by
      simpa using LinearMap.image_convexHull
        (mixedPointFlattening n p :
          MixedRealPoint n p →ₗ[ℝ] (Fin (n + p) → ℝ))
        (nonnegative_rational_mixed_integer_points A G b)
    rw [hconv] at himage
    exact himage
  rcases exists_vertex_convex_combination_add_extreme_ray_conic_combination
      hP_polyhedron hP_pointed huP with
    ⟨vertexPart, vertices, hvertices, _hverticesIndependent, hvertexPart,
      _hverticesCard, q, rays, hrays, _hraysIndependent, hqSpan,
      coeff, hcoeff, huDecomp⟩
  have hq : q ≤ n + p := by
    calc
      q ≤ Module.finrank ℝ (Submodule.span ℝ (recessionCone P)) := hqSpan
      _ ≤ Module.finrank ℝ (Fin (n + p) → ℝ) := Submodule.finrank_le _
      _ = n + p := by simp
  choose vertexQ hvertexQ hvertexQSize using
    fun w : ↑vertices ↦
      vertex_size (nonnegativeMixedFlatMatrix A G) (nonnegativeMixedFlatRhs b) (L + 3)
        hflatA hflatb w (hvertices w.property)
  choose scale hscalePos rayQ hrayQ hrayQSize using
    fun j : Fin q ↦
      ray_size (nonnegativeMixedFlatMatrix A G) (nonnegativeMixedFlatRhs b) (L + 3)
        hflatA hflatb (rays j) (hrays j)
  let rayInt : Fin q → Fin (n + p) → ℤ :=
    fun j ↦ common_denominator_scaled_vector (rayQ j)
  let rayScale : Fin q → ℝ :=
    fun j ↦ (rational_vector_common_denominator (rayQ j) : ℝ) * scale j
  have hrayScalePos : ∀ j, 0 < rayScale j := by
    intro j
    exact mul_pos (by exact_mod_cast rationalVectorCommonDenominator_pos (rayQ j)) (hscalePos j)
  have hrayInt_eq :
      ∀ j, (fun k ↦ (rayInt j k : ℝ)) = rayScale j • rays j := by
    intro j
    calc
      (fun k ↦ (rayInt j k : ℝ)) =
          (rational_vector_common_denominator (rayQ j) : ℝ) •
            (fun k ↦ (rayQ j k : ℝ)) := by
              simpa [rayInt] using commonDenominatorScaledVector_eq_smul_real (rayQ j)
      _ = (rational_vector_common_denominator (rayQ j) : ℝ) •
            (scale j • rays j) := by rw [hrayQ j]
      _ = rayScale j • rays j := by rw [smul_smul]
  have hrayIntSize :
      ∀ j, EncodingSize.integerVector (rayInt j) ≤ (n + p) * R := by
    intro j
    calc
      EncodingSize.integerVector (rayInt j) ≤
          (n + p) * EncodingSize.rationalVector (rayQ j) := by
            simpa [rayInt] using common_denominator_scaled_vector_encoding_size_le (rayQ j)
      _ ≤ (n + p) * R := by
        apply Nat.mul_le_mul_left
        simpa [R, T, Nat.add_assoc] using hrayQSize j
  have hrayNonnegative : ∀ j, 0 ≤ rays j := by
    intro j
    exact recessionDirection_nonnegative_of_nonnegative hP_nonempty hP_nonnegative
      (isExtremeRayOfPolyhedron_mem_recessionCone (hrays j))
  have hrayIntNonnegative : ∀ j k, 0 ≤ rayInt j k := by
    intro j k
    have hreal : (0 : ℝ) ≤ (rayInt j k : ℝ) := by
      have hcoord := congrFun (hrayInt_eq j) k
      simp only [Pi.smul_apply, smul_eq_mul] at hcoord
      rw [hcoord]
      exact mul_nonneg (hrayScalePos j).le (hrayNonnegative j k)
    exact_mod_cast hreal
  have hcoeff_lt : ∀ j, coeff j < rayScale j := by
    intro j
    by_contra hnot
    have hscale_le : rayScale j ≤ coeff j := le_of_not_gt hnot
    have hminusP : u - (fun k ↦ (rayInt j k : ℝ)) ∈ P := by
      have hminus := sub_scaledRay_mem_of_decomposition rays coeff
        (P := P) (u := u) (v := vertexPart)
        (convexHull_min (fun w hw ↦ extremePoints_subset (hvertices hw))
          (rationalMatrixPolyhedron_convex
            (nonnegativeMixedFlatMatrix A G) (nonnegativeMixedFlatRhs b)) hvertexPart)
        (fun k ↦ isExtremeRayOfPolyhedron_mem_recessionCone (hrays k)) hcoeff huDecomp j
        hscale_le
      rw [← hrayInt_eq j] at hminus
      exact hminus
    have hplusP : u + (fun k ↦ (rayInt j k : ℝ)) ∈ P := by
      have hzRec : (fun k ↦ (rayInt j k : ℝ)) ∈ recessionCone P := by
        rw [hrayInt_eq j]
        exact smul_mem_recessionCone
          (isExtremeRayOfPolyhedron_mem_recessionCone (hrays j)) (hrayScalePos j).le
      simpa using (mem_recessionCone_iff.mp hzRec) huP 1 zero_le_one
    have huFirst : ∀ i : Fin n, u (Fin.castAdd p i) = (x i : ℝ) := by
      intro i
      dsimp [u]
      rw [mixedPointFlattening_apply]
      simpa [Fin.appendEquiv] using congrFun hx i
    have hminusInt :
        (fun i : Fin n ↦
          (u - fun k ↦ (rayInt j k : ℝ)) (Fin.castAdd p i)) ∈ integerVectors n := by
      rw [mem_integerVectors_iff]
      refine ⟨fun i ↦ x i - rayInt j (Fin.castAdd p i), ?_⟩
      funext i
      simp [huFirst i]
    have hplusInt :
        (fun i : Fin n ↦
          (u + fun k ↦ (rayInt j k : ℝ)) (Fin.castAdd p i)) ∈ integerVectors n := by
      rw [mem_integerVectors_iff]
      refine ⟨fun i ↦ x i + rayInt j (Fin.castAdd p i), ?_⟩
      funext i
      simp [huFirst i]
    have hminusImage :
        u - (fun k ↦ (rayInt j k : ℝ)) ∈
          mixedPointFlattening n p '' nonnegative_rational_mixed_integer_points A G b :=
      mem_image_nonnegativeMixedIntegerPoints_iff.mpr ⟨hminusP, hminusInt⟩
    have hplusImage :
        u + (fun k ↦ (rayInt j k : ℝ)) ∈
          mixedPointFlattening n p '' nonnegative_rational_mixed_integer_points A G b :=
      mem_image_nonnegativeMixedIntegerPoints_iff.mpr ⟨hplusP, hplusInt⟩
    have hminusEq :
        u - (fun k ↦ (rayInt j k : ℝ)) = u :=
      (mem_extremePoints_iff_left.mp huExtreme).2 _
        (subset_convexHull ℝ _ hminusImage) _
        (subset_convexHull ℝ _ hplusImage)
        (mem_openSegment_sub_add u (fun k ↦ (rayInt j k : ℝ)))
    have hrayIntZero : (fun k ↦ (rayInt j k : ℝ)) = 0 := sub_eq_self.mp hminusEq
    have hscaledZero : rayScale j • rays j = 0 := by
      rw [← hrayInt_eq j]
      exact hrayIntZero
    have hrayZero : rays j = 0 := (smul_eq_zero.mp hscaledZero).resolve_left
      (ne_of_gt (hrayScalePos j))
    exact (extremeRay_ne_zero (isExtremeRayOfPolyhedron_iff.mp (hrays j))) hrayZero
  have hvertexCoordinate :
      ∀ k : Fin (n + p), vertexPart k < (2 : ℝ) ^ V := by
    intro k
    have hhalfspace : Convex ℝ {w : Fin (n + p) → ℝ | w k < (2 : ℝ) ^ V} := by
      simpa using convex_halfSpace_lt
        (LinearMap.proj k : (Fin (n + p) → ℝ) →ₗ[ℝ] ℝ).isLinear
        ((2 : ℝ) ^ V)
    refine convexHull_min ?_ hhalfspace hvertexPart
    intro w hw
    let ws : ↑vertices := ⟨w, hw⟩
    have hcoordSize : EncodingSize.rational (vertexQ ws k) ≤ V := by
      have hone :
          EncodingSize.rational (vertexQ ws k) ≤
            EncodingSize.rationalVector (vertexQ ws) := by
        rw [EncodingSize.rationalVector_eq_sum]
        exact Finset.single_le_sum
          (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n + p)))) ↦
            Nat.zero_le (EncodingSize.rational (vertexQ ws i)))
          (Finset.mem_univ k)
      exact hone.trans (by simpa [V, T, Nat.add_assoc] using hvertexQSize ws)
    have hpow :
        (2 : ℝ) ^ EncodingSize.rational (vertexQ ws k) ≤ (2 : ℝ) ^ V :=
      pow_le_pow_right₀ (by norm_num) hcoordSize
    calc
      w k = (vertexQ ws k : ℝ) := congrFun (hvertexQ ws) k
      _ ≤ |(vertexQ ws k : ℝ)| := le_abs_self _
      _ < (2 : ℝ) ^ EncodingSize.rational (vertexQ ws k) :=
        abs_ratCast_lt_twoPow_encoding _
      _ ≤ (2 : ℝ) ^ V := hpow
  have hcoordinateEncoding :
      ∀ i : Fin n,
        EncodingSize.integer (x i) ≤ V + (n + p) * R + (n + p) + 4 := by
    intro i
    let k : Fin (n + p) := Fin.castAdd p i
    have huFirst : u k = (x i : ℝ) := by
      dsimp [u]
      rw [mixedPointFlattening_apply]
      simpa [k, Fin.appendEquiv] using congrFun hx i
    have hterm : ∀ j, coeff j * rays j k ≤ (rayInt j k : ℝ) := by
      intro j
      have hz := congrFun (hrayInt_eq j) k
      simp only [Pi.smul_apply, smul_eq_mul] at hz
      rw [hz]
      exact mul_le_mul_of_nonneg_right (hcoeff_lt j).le (hrayNonnegative j k)
    have hsum :
        ∑ j, coeff j * rays j k ≤ ∑ j, (rayInt j k : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    have hrayCoordinate : ∀ j, (rayInt j k).natAbs < 2 ^ ((n + p) * R) := by
      intro j
      have hentry : EncodingSize.integer (rayInt j k) ≤
          EncodingSize.integerVector (rayInt j) := by
        rw [EncodingSize.integerVector_eq_sum]
        exact Finset.single_le_sum
          (fun l (_ : l ∈ (Finset.univ : Finset (Fin (n + p)))) ↦
            Nat.zero_le (EncodingSize.integer (rayInt j l)))
          (Finset.mem_univ k)
      have hsize : Nat.size (rayInt j k).natAbs ≤ (n + p) * R := by
        have := hentry.trans (hrayIntSize j)
        simp only [EncodingSize.integer_eq] at this
        omega
      exact Nat.lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by decide) hsize)
    have hrayCast : ∀ j, (rayInt j k : ℝ) < (2 : ℝ) ^ ((n + p) * R) := by
      intro j
      have hnonneg := hrayIntNonnegative j k
      have hcoord := hrayCoordinate j
      have hnatCast :
          ((rayInt j k).natAbs : ℝ) < (2 : ℝ) ^ ((n + p) * R) := by
        exact_mod_cast hcoord
      calc
        (rayInt j k : ℝ) = |(rayInt j k : ℝ)| :=
          (abs_of_nonneg (Int.cast_nonneg hnonneg)).symm
        _ = ((rayInt j k).natAbs : ℝ) := by
          rw [← Int.cast_abs]
          exact (Nat.cast_natAbs (rayInt j k)).symm
        _ < (2 : ℝ) ^ ((n + p) * R) := hnatCast
    have hsumBound :
        ∑ j, (rayInt j k : ℝ) ≤ (q : ℝ) * (2 : ℝ) ^ ((n + p) * R) := by
      calc
        ∑ j, (rayInt j k : ℝ) ≤ ∑ _j : Fin q, (2 : ℝ) ^ ((n + p) * R) :=
          Finset.sum_le_sum fun j _ ↦ (hrayCast j).le
        _ = (q : ℝ) * (2 : ℝ) ^ ((n + p) * R) := by simp
    have hrealBound :
        (x i : ℝ) < (2 : ℝ) ^ V + (q : ℝ) * (2 : ℝ) ^ ((n + p) * R) := by
      calc
        (x i : ℝ) = vertexPart k + ∑ j, coeff j * rays j k := by
          rw [← huFirst]
          have hcoord := congrFun huDecomp k
          simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcoord
        _ ≤ vertexPart k + ∑ j, (rayInt j k : ℝ) := add_le_add_right hsum _
        _ < (2 : ℝ) ^ V + ∑ j, (rayInt j k : ℝ) :=
          add_lt_add_left (hvertexCoordinate k) _
        _ ≤ (2 : ℝ) ^ V + (q : ℝ) * (2 : ℝ) ^ ((n + p) * R) :=
          add_le_add_right hsumBound _
    have hxiNonnegative : 0 ≤ x i := by
      have huNonnegative : (0 : ℝ) ≤ u k := hP_nonnegative u huP k
      rw [huFirst] at huNonnegative
      simpa only [Int.cast_nonneg_iff] using huNonnegative
    have hnatBound :
        (x i).natAbs < 2 ^ V + q * 2 ^ ((n + p) * R) := by
      have hcastNatAbs : ((x i).natAbs : ℝ) = (x i : ℝ) := by
        calc
          ((x i).natAbs : ℝ) = ((|x i| : ℤ) : ℝ) := Nat.cast_natAbs (x i)
          _ = |(x i : ℝ)| := Int.cast_abs
          _ = (x i : ℝ) := abs_of_nonneg (Int.cast_nonneg hxiNonnegative)
      have hrealNatAbs :
          ((x i).natAbs : ℝ) <
            (((2 ^ V + q * 2 ^ ((n + p) * R) : ℕ) : ℝ)) := by
        rw [hcastNatAbs]
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hrealBound
      exact_mod_cast hrealNatAbs
    have henc := integerEncoding_le_of_lt_twoPow_add_mul
      (x i).natAbs V q ((n + p) * R) hnatBound
    simp only [EncodingSize.integer_eq]
    exact henc.trans (by omega)
  have hintegerVector :
      EncodingSize.integerVector x ≤
        n * (V + (n + p) * R + (n + p) + 4) := by
    rw [EncodingSize.integerVector_eq_sum]
    calc
      ∑ i : Fin n, EncodingSize.integer (x i) ≤
          ∑ _i : Fin n, (V + (n + p) * R + (n + p) + 4) :=
        Finset.sum_le_sum fun i _ ↦ hcoordinateEncoding i
      _ = n * (V + (n + p) * R + (n + p) + 4) := by simp
  have hn : n ≤ T := by omega
  have hd : n + p ≤ T := by omega
  have hinside :
      V + (n + p) * R + (n + p) + 4 ≤ V + T * R + T + 4 := by
    exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right R hd) V) hd) 4
  calc
    EncodingSize.integerVector x ≤
        n * (V + (n + p) * R + (n + p) + 4) := hintegerVector
    _ ≤ T * (V + T * R + T + 4) := Nat.mul_le_mul hn hinside
    _ = blockBound T := by simp only [blockBound, V, R, vr_eval]

end

/- Theorem 4.36. A nonempty nonnegative hull has a vertex. -/
section
variable {m n p : ℕ}

private lemma nonnegativeMixedIntegerHull_nonnegative
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℚ}
    {xy : MixedRealPoint n p}
    (hxy : xy ∈ convexHull ℝ (nonnegative_rational_mixed_integer_points A G b)) :
    0 ≤ xy.1 ∧ 0 ≤ xy.2 := by

  have horthant :
      xy ∈ {uv : MixedRealPoint n p | 0 ≤ uv.1 ∧ 0 ≤ uv.2} := by
    refine convexHull_min ?_ ?_ hxy
    · intro uv huv
      have huvPoly := (mem_mixed_integer_points_iff.mp huv).1
      exact ⟨huvPoly.2.1, huvPoly.2.2⟩
    · intro u hu v hv a c ha hc hac

      constructor
      · intro i
        exact add_nonneg (smul_nonneg ha (hu.1 i)) (smul_nonneg hc (hv.1 i))
      · intro j
        exact add_nonneg (smul_nonneg ha (hu.2 j)) (smul_nonneg hc (hv.2 j))
  exact horthant

private lemma hullPointed
    {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP_nonempty : P.Nonempty)
    (hP_nonnegative : ∀ u ∈ P, 0 ≤ u) :
    is_pointed P := by

  rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
  intro r hr
  rcases hP_nonempty with ⟨u, hu⟩
  funext i
  by_contra hri
  have hri' : r i ≠ 0 := by simpa using hri
  have htranslated :=
    (mem_linealitySpace_iff.mp hr) hu (-((u i + 1) / r i))
  have hnonnegative := hP_nonnegative _ htranslated i

  have hcoord :
      (u + (-((u i + 1) / r i)) • r) i = -1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hri']
    ring
  rw [hcoord] at hnonnegative
  norm_num at hnonnegative

private abbrev nonnegativeMixedHullFlattening (n p : ℕ) :
    MixedRealPoint n p ≃ₗ[ℝ] (Fin (n + p) → ℝ) :=
  (Fin.appendEquiv n p).toLinearEquiv
    (Theorem15Support.isLinearMap_appendEquiv (n := n) (p := p))

private lemma nonnegativeMixedHullFlattening_apply (xy : MixedRealPoint n p) :
    nonnegativeMixedHullFlattening n p xy = Fin.appendEquiv n p xy := by

  rfl

private lemma nonnegativeMixedIntegerHull_extremePoints_nonempty
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ)
    (b : Fin m → ℚ)
    (hfeasible : Set.Nonempty (nonnegative_rational_mixed_integer_points A G b)) :
    Set.Nonempty
      ((convexHull ℝ
        (nonnegative_rational_mixed_integer_points A G b)).extremePoints ℝ) := by
  let H := convexHull ℝ (nonnegative_rational_mixed_integer_points A G b)
  let e := nonnegativeMixedHullFlattening n p

  have hflatRational : is_rational_polyhedron (e '' H) := by
    simpa [H, e, is_rational_mixed_polyhedron, nonnegativeMixedHullFlattening] using
      (nonnegative_rational_mixed_integer_hull_is_rational_mixed_polyhedron A G b)
  have hflatPolyhedron : is_polyhedron (e '' H) := by
    rcases hflatRational with ⟨q, M, c, hpresentation⟩
    exact ⟨q, M.map (Rat.castHom ℝ), fun i ↦ (c i : ℝ), hpresentation⟩
  have hflatNonempty : Set.Nonempty (e '' H) := by
    rcases hfeasible with ⟨xy, hxy⟩
    exact ⟨e xy, xy, subset_convexHull ℝ _ hxy, rfl⟩
  have hflatNonnegative : ∀ u ∈ e '' H, 0 ≤ u := by
    rintro u ⟨xy, hxy, rfl⟩
    have hxyNonnegative := nonnegativeMixedIntegerHull_nonnegative hxy
    intro k
    refine Fin.addCases ?_ ?_ k
    · intro i
      simpa [e, nonnegativeMixedHullFlattening_apply, Fin.appendEquiv] using
        hxyNonnegative.1 i
    · intro j
      simpa [e, nonnegativeMixedHullFlattening_apply, Fin.appendEquiv] using
        hxyNonnegative.2 j
  have hflatPointed : is_pointed (e '' H) :=
    hullPointed hflatNonempty hflatNonnegative

  obtain ⟨u, hu⟩ :=
    (polyhedron_extremePoints_nonempty_iff_is_pointed
      hflatPolyhedron hflatNonempty).2 hflatPointed
  rw [← image_extremePoints e H] at hu
  rcases hu with ⟨xy, hxy, _⟩
  exact ⟨xy, hxy⟩

end

/- Corollary 4.37. Split each unrestricted variable into two nonnegative parts. -/
variable {m n : ℕ}

private def integerVariableSplitMatrix (A : Matrix (Fin m) (Fin n) ℚ) :
    Matrix (Fin m) (Fin (n + n)) ℚ :=
  fun i ↦ Fin.append (A i) (fun j ↦ -A i j)

private def integerVariableDifference (u : Fin (n + n) → ℤ) : Fin n → ℤ :=
  fun j ↦ u (Fin.castAdd n j) - u (Fin.natAdd n j)

private def integerVariableParts (x : Fin n → ℤ) : Fin (n + n) → ℤ :=
  Fin.append (fun j ↦ max 0 (x j)) (fun j ↦ max 0 (-x j))

private lemma integerVariableDifference_parts (x : Fin n → ℤ) :
    integerVariableDifference (integerVariableParts x) = x := by

  funext j
  rw [integerVariableDifference, integerVariableParts, Fin.append_left, Fin.append_right]
  simpa only [max_comm] using max_zero_sub_max_neg_zero_eq_self (x j)

private lemma integerVariableParts_nonnegative (x : Fin n → ℤ) :
    0 ≤ integerVariableParts x := by

  intro k
  refine Fin.addCases ?_ ?_ k
  · intro j
    rw [integerVariableParts, Fin.append_left]
    exact le_max_left _ _
  · intro j
    rw [integerVariableParts, Fin.append_right]
    exact le_max_left _ _

private lemma integerVariableSplitMatrix_encoding_le
    {A : Matrix (Fin m) (Fin n) ℚ} {L : ℕ}
    (hA : ∀ i j, EncodingSize.rational (A i j) ≤ L) :
    ∀ i j, EncodingSize.rational (integerVariableSplitMatrix A i j) ≤ L := by

  intro i j
  refine Fin.addCases ?_ ?_ j
  · intro k
    rw [integerVariableSplitMatrix, Fin.append_left]
    exact hA i k
  · intro k
    rw [integerVariableSplitMatrix, Fin.append_right]
    simpa [EncodingSize.rational_eq] using hA i k

private lemma integerVariableSplitMatrix_mulVec
    (A : Matrix (Fin m) (Fin n) ℚ) (u : Fin (n + n) → ℤ) :
    (integerVariableSplitMatrix A).map (Rat.castHom ℝ) *ᵥ (fun k ↦ (u k : ℝ)) =
      A.map (Rat.castHom ℝ) *ᵥ (fun j ↦ (integerVariableDifference u j : ℝ)) := by

  ext i
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_add]
  simp only [Matrix.map_apply, integerVariableSplitMatrix, Fin.append_left,
    integerVariableDifference, Int.cast_sub]
  simp_rw [Fin.append_right]
  simp only [map_neg, neg_mul, mul_sub, Finset.sum_sub_distrib]
  simp only [Finset.sum_neg_distrib, sub_eq_add_neg]

private lemma integerVariableParts_mem_nonnegativeSplit
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {x : Fin n → ℤ}
    (hx : Int.cast ∘ x ∈ rational_matrix_polyhedron A b) :
    ((fun k ↦ (integerVariableParts x k : ℝ)), (0 : Fin 0 → ℝ)) ∈
      nonnegative_rational_mixed_integer_points (integerVariableSplitMatrix A)
        (0 : Matrix (Fin m) (Fin 0) ℚ) b := by

  rw [nonnegative_rational_mixed_integer_points, mem_mixed_integer_points_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [mem_rational_mixed_polyhedron_iff, integerVariableSplitMatrix_mulVec]
    rw [mem_rational_matrix_polyhedron] at hx
    simpa [integerVariableDifference_parts] using hx
  · intro k
    exact Int.cast_nonneg (integerVariableParts_nonnegative x k)
  · intro k
    exact Fin.elim0 k
  · rw [mem_mixed_integer_lattice_exists_iff]
    exact ⟨integerVariableParts x, rfl⟩

private lemma integerVariableDifference_mem_of_split_mem
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {u : Fin (n + n) → ℤ} {y : Fin 0 → ℚ}
    (hu : ((fun k ↦ (u k : ℝ)), fun k ↦ (y k : ℝ)) ∈
      nonnegative_rational_mixed_integer_points (integerVariableSplitMatrix A)
        (0 : Matrix (Fin m) (Fin 0) ℚ) b) :
    Int.cast ∘ integerVariableDifference u ∈ rational_matrix_polyhedron A b := by

  have hpolyhedron := (mem_mixed_integer_points_iff.mp hu).1.1
  rw [mem_rational_mixed_polyhedron_iff, integerVariableSplitMatrix_mulVec] at hpolyhedron
  rw [mem_rational_matrix_polyhedron]
  simpa using hpolyhedron

private lemma integerEncoding_sub_le_add (a b : ℤ) :
    EncodingSize.integer (a - b) ≤ EncodingSize.integer a + EncodingSize.integer b := by

  have habs : (a - b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_sub_le a b
  have ha : a.natAbs < 2 ^ Nat.size a.natAbs := Nat.lt_size_self _
  have hb : b.natAbs < 2 ^ Nat.size b.natAbs := Nat.lt_size_self _
  have hpowA :
      2 ^ Nat.size a.natAbs ≤ 2 ^ (Nat.size a.natAbs + Nat.size b.natAbs) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpowB :
      2 ^ Nat.size b.natAbs ≤ 2 ^ (Nat.size a.natAbs + Nat.size b.natAbs) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have habsLt :
      (a - b).natAbs < 2 ^ (Nat.size a.natAbs + Nat.size b.natAbs + 1) := by
    calc
      (a - b).natAbs ≤ a.natAbs + b.natAbs := habs
      _ < 2 ^ Nat.size a.natAbs + 2 ^ Nat.size b.natAbs := Nat.add_lt_add ha hb
      _ ≤ 2 ^ (Nat.size a.natAbs + Nat.size b.natAbs) +
          2 ^ (Nat.size a.natAbs + Nat.size b.natAbs) := Nat.add_le_add hpowA hpowB
      _ = 2 ^ (Nat.size a.natAbs + Nat.size b.natAbs + 1) := by
        simp [pow_succ, Nat.mul_two]
  have hsize :
      Nat.size (a - b).natAbs ≤ Nat.size a.natAbs + Nat.size b.natAbs + 1 :=
    Nat.size_le.mpr habsLt
  simp only [EncodingSize.integer_eq]
  omega

private lemma integerVector_difference_le (u : Fin (n + n) → ℤ) :
    EncodingSize.integerVector (integerVariableDifference u) ≤
      EncodingSize.integerVector u := by

  rw [EncodingSize.integerVector_eq_sum, EncodingSize.integerVector_eq_sum,
    Fin.sum_univ_add]
  simpa [integerVariableDifference, Finset.sum_add_distrib] using
    (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦
      integerEncoding_sub_le_add (u (Fin.castAdd n j)) (u (Fin.natAdd n j)))


/-- Explicit Corollary 4.37. The unrestricted variables give two blocks
of n coordinates, with no continuous variables. -/
theorem small_witness (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (L : ℕ)
    (hA : ∀ i j, EncodingSize.rational (A i j) ≤ L)
    (hb : ∀ i, EncodingSize.rational (b i) ≤ L)
    (hf : contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃ x ∈ points A b, EncodingSize.integerVector x ≤ blockBound (n + n + L) := by
  obtain ⟨x, hx⟩ := contains_integral_point_iff.mp hf
  let G : Matrix (Fin m) (Fin 0) ℚ := 0
  have hG : ∀ i j, EncodingSize.rational (G i j) ≤ L := fun _ j ↦ Fin.elim0 j
  obtain ⟨xy, hxy⟩ := nonnegativeMixedIntegerHull_extremePoints_nonempty
    (integerVariableSplitMatrix A) G b
    ⟨((fun k ↦ (integerVariableParts x k : ℝ)), (0 : Fin 0 → ℝ)),
      integerVariableParts_mem_nonnegativeSplit hx⟩
  obtain ⟨u, hu⟩ := integralBlock_of_extremeMixedHull hxy
  have hsize := block_size _ _ _ L (integerVariableSplitMatrix_encoding_le hA) hG hb xy hxy u hu
  have hmem := extremePoints_convexHull_subset hxy
  refine ⟨integerVariableDifference u, ?_, (integerVector_difference_le u).trans hsize⟩
  apply integerVariableDifference_mem_of_split_mem (y := 0)
  convert hmem using 1
  exact Prod.ext hu.symm (Subsingleton.elim _ _)

/-- One explicit choice of the coefficient in finiteSearch. -/
def coefficient : ℕ := 6 * (40 * 513^5) + 12

theorem majorant (n s : ℕ) :
    blockBound (n + n + s) ≤ coefficient * (n + s + 1)^17 := by
  let t := n + n + s
  let x := n + s + 1
  let c : ℕ := 40 * 513^5
  have hx : 1 ≤ x := by unfold x; omega
  have ht : t ≤ 2 * x := by unfold t x; omega
  have hs : t + 3 + 3 ≤ 8 * x := by unfold t x; omega
  have h3 : 1 ≤ x^3 := Nat.one_le_pow _ _ hx
  have h16 : x ≤ x^16 := by simpa only [pow_one] using Nat.pow_le_pow_right hx (show 1 ≤ 16 by decide)
  have hV : vertexBound (t + 3) ≤ c * x^15 := by
    have hbase : (t + 3 + 3)^3 + 1 ≤ 513 * x^3 := by
      have hh := Nat.pow_le_pow_left hs 3
      rw [mul_pow] at hh
      omega
    calc
      _ ≤ 40 * (513 * x^3)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase 5)
      _ = _ := by unfold c; ring
  have hV' := hV.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hx (show 15 ≤ 16 by decide)))
  have hTV : t * vertexBound (t + 3) ≤ 2 * c * x^16 :=
    (Nat.mul_le_mul ht hV).trans_eq (by ring)
  have hinside : vertexBound (t + 3) + t * vertexBound (t + 3) + t + 4 ≤
      (3 * c + 6) * x^16 := by
    rw [add_mul (3 * c) 6, mul_assoc 3 c]
    rw [mul_assoc 2 c] at hTV
    omega
  exact (Nat.mul_le_mul ht hinside).trans_eq (by unfold coefficient c; ring)

/-- A finite search with no supplied radius, covering every rational system.
The potentially exponential number of candidates is not a polynomial cost. -/
def search (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :=
  finiteSearch coefficient 17 A b

theorem search_correct (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (∀ z, (search A b).answer = some z → Int.cast ∘ z ∈ rational_matrix_polyhedron A b) ∧
    ((search A b).answer = none ↔ ¬ contains_integral_point (rational_matrix_polyhedron A b)) := by
  let s := rational_linear_system_encoding_size A b
  have hA (i : Fin m) (j : Fin n) : EncodingSize.rational (A i j) ≤ s := by
    have hr : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
      Finset.single_le_sum (f := fun i ↦ EncodingSize.rationalVector (A i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact (length_entry (A i) j).trans (hr.trans (Nat.le_add_right _ _))
  have hb (i : Fin m) : EncodingSize.rational (b i) ≤ s :=
    (length_entry b i).trans (Nat.le_add_left _ _)
  unfold search finiteSearch
  apply bounded_search
  intro hf
  obtain ⟨x, hx, hs⟩ := small_witness A b s hA hb hf
  refine ⟨x, hx, fun i ↦ (mem_interval _ _).mpr ?_⟩
  exact (natAbs_lt_twoPow_of_integerVectorEncoding_le (hs.trans (majorant n s)) i).le

end FlatnessBits.BranchSearch.Explicit
