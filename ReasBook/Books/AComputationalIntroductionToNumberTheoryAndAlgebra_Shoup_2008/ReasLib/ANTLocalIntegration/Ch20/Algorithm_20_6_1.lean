/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.Berlekamp
noncomputable def rowPower {F : Type*} [Field F] (f a : F[X]) (i : ℕ) : F[X] := (a^i)%ₘ f
theorem b1_power_invariant {F : Type*} [Field F] [Fintype F] (f a : F[X])
    (hf : f.Monic) (ha : AdjoinRoot.mk f a=(AdjoinRoot.root f)^(Fintype.card F)) (i : ℕ) :
    AdjoinRoot.mk f (rowPower f a i)=((AdjoinRoot.root f)^i)^(Fintype.card F) := by
      unfold rowPower
      rw [← AdjoinRoot.modByMonicHom_mk hf, AdjoinRoot.mk_leftInverse hf _, map_pow, ha,
        ← pow_mul, Nat.mul_comm, pow_mul]
def BasisOutput {F : Type*} [Field F] [Fintype F] (f : F[X]) (out : FieldRAM.Output F) : Prop :=
  ∃ (r : ℕ) (g : Fin r → F[X]) (b : Module.Basis (Fin r) F (fixedSubalgebra f)),
    (∀ i, (g i).degree < f.degree ∧ AdjoinRoot.mk f (g i)=((b i : fixedSubalgebra f):AdjoinRoot f)) ∧
      out.naturals=r::(List.ofFn fun i ↦ (g i).natDegree+1) ∧
      out.fields=((List.ofFn g).map polynomialCoefficients).flatten
open scoped Matrix

private theorem b1Matrix_row {F : Type*} [Field F] [Fintype F] {f : F[X]}
    (hf : f.Monic) :
    matrixQ f =
      (LinearMap.toMatrix (AdjoinRoot.powerBasisAux' hf) (AdjoinRoot.powerBasisAux' hf)
        (rho f))ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply,
    AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  have bp : AdjoinRoot.powerBasisAux' hf i = AdjoinRoot.root f ^ i.val :=
    (AdjoinRoot.powerBasis' hf).basis_eq_pow i
  rw [bp]
  have entry : rho f (AdjoinRoot.root f ^ i.val) =
      AdjoinRoot.mk f (X ^ (Fintype.card F * i.val) - X ^ i.val) := by
    change (AdjoinRoot.root f ^ i.val) ^ Fintype.card F - AdjoinRoot.root f ^ i.val = _
    simp only [map_sub, map_pow, AdjoinRoot.mk_X, ← pow_mul]
    rw [Nat.mul_comm i.val]
  rw [entry, AdjoinRoot.modByMonicHom_mk]
  rfl

noncomputable def b1CoordinateLift {F : Type*} [Field F] {f : F[X]}
    (hf : f.Monic) : (Fin f.natDegree → F) ≃ₗ[F] AdjoinRoot f :=
  (AdjoinRoot.powerBasisAux' hf).equivFun.symm

private theorem b1CoordinateLift_apply {F : Type*} [Field F] {f : F[X]}
    (hf : f.Monic) (v : Fin f.natDegree → F) :
    b1CoordinateLift hf v = AdjoinRoot.mk f (∑ j, Polynomial.monomial j.val (v j)) :=
  rfl

theorem b1Coordinate_fixes_iff {F : Type*} [Field F] [Fintype F] {f : F[X]}
    (hf : f.Monic) (v : Fin f.natDegree → F) :
    v ∈ LinearMap.ker (matrixQ f).vecMulLinear ↔ b1CoordinateLift hf v ∈ fixedSubalgebra f := by
  let b := AdjoinRoot.powerBasisAux' hf
  let x := b1CoordinateLift hf v
  have hrepr : (b.repr x : Fin f.natDegree → F) = v := b.equivFun.apply_symm_apply v
  have hvec : (matrixQ f).vecMulLinear v = b.equivFun (rho f x) := by
    rw [b1Matrix_row hf, Matrix.vecMulLinear_transpose]
    have work := LinearMap.toMatrix_mulVec_repr b b (rho f) x
    change (LinearMap.toMatrix b b (rho f)) *ᵥ v = _
    simpa only [hrepr, Module.Basis.equivFun_apply] using work
  rw [LinearMap.mem_ker, hvec, ← map_zero b.equivFun, b.equivFun.injective.eq_iff]
  change x ^ Fintype.card F - x = 0 ↔ x ^ Fintype.card F = x
  exact sub_eq_zero

noncomputable def b1KernelEquiv {F : Type*} [Field F] [Fintype F] {f : F[X]}
    (hf : f.Monic) : LinearMap.ker (matrixQ f).vecMulLinear ≃ₗ[F] fixedSubalgebra f where
  toFun x := ⟨b1CoordinateLift hf x, (b1Coordinate_fixes_iff hf x).mp x.property⟩
  invFun y := ⟨(b1CoordinateLift hf).symm y, (b1Coordinate_fixes_iff hf _).mpr
    (by rw [LinearEquiv.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext ((b1CoordinateLift hf).symm_apply_apply x)
  right_inv y := Subtype.ext ((b1CoordinateLift hf).apply_symm_apply y)
  map_add' x y := Subtype.ext ((b1CoordinateLift hf).map_add x y)
  map_smul' c x := Subtype.ext ((b1CoordinateLift hf).map_smul c x)

theorem b1KernelEquiv_apply {F : Type*} [Field F] [Fintype F] {f : F[X]}
    (hf : f.Monic) (v : LinearMap.ker (matrixQ f).vecMulLinear) :
    (b1KernelEquiv hf v : AdjoinRoot f) =
      AdjoinRoot.mk f (∑ j, Polynomial.monomial j.val (v.1 j)) :=
  b1CoordinateLift_apply hf v


/-- The representative of a coefficient vector in the polynomial basis. -/
noncomputable def b1RowPolynomial {F : Type*} [Field F] {n : ℕ} (v : Fin n → F) : F[X] :=
  ∑ j, Polynomial.monomial j.val (v j)

theorem b1RowPolynomial_coeff {F : Type*} [Field F] {n : ℕ} (v : Fin n → F) (j : Fin n) :
    (b1RowPolynomial v).coeff j.val = v j := by
  unfold b1RowPolynomial
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_eq_val,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem b1RowPolynomial_degree {F : Type*} [Field F] {n : ℕ} (v : Fin n → F) :
    (b1RowPolynomial v).degree < (n : WithBot ℕ) := by
  unfold b1RowPolynomial
  simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
  exact Polynomial.degree_sum_fin_lt _

theorem b1BasisOutput_of_rows {F : Type*} [Field F] [Fintype F] {f : F[X]}
    (hf : f.Monic) {r : ℕ} (v : Fin r → Fin f.natDegree → F)
    (hind : LinearIndependent F v)
    (hspan : Submodule.span F (Set.range v) = LinearMap.ker (matrixQ f).vecMulLinear)
    (out : FieldRAM.Output F)
    (hn : out.naturals = r :: List.ofFn (fun i ↦ (b1RowPolynomial (v i)).natDegree + 1))
    (ho : out.fields = ((List.ofFn fun i ↦ b1RowPolynomial (v i)).map polynomialCoefficients).flatten) :
    BasisOutput f out := by
  let g : Fin r → F[X] := fun i ↦ b1RowPolynomial (v i)
  let e := (LinearEquiv.ofEq _ _ hspan).trans (b1KernelEquiv hf)
  refine ⟨r, g, (Module.Basis.span hind).map e, fun i ↦ ⟨?_, ?_⟩, hn, ho⟩
  · rw [Polynomial.degree_eq_natDegree hf.ne_zero]
    exact b1RowPolynomial_degree (v i)
  · unfold g
    rw [Module.Basis.map_apply]
    change _ = (b1KernelEquiv hf ((LinearEquiv.ofEq _ _ hspan) (Module.Basis.span hind i)) :
      AdjoinRoot f)
    rw [b1KernelEquiv_apply]
    simp only [LinearEquiv.coe_ofEq_apply, Module.Basis.coe_span_apply]
    rfl

theorem b1RowPolynomial_coeff_outside {F : Type*} [Field F] {n : ℕ} (v : Fin n → F)
    {j : ℕ} (hj : n ≤ j) : (b1RowPolynomial v).coeff j = 0 := by
  unfold b1RowPolynomial
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [Polynomial.coeff_monomial, if_neg]
  exact fun e ↦ (Nat.not_lt_of_ge hj) (e ▸ i.isLt)

/-- A reverse scan's final nonzero coefficient fixes both the width and the
exact dense encoding of the polynomial representative. -/
theorem b1RowPolynomial_of_last_nonzero {F : Type*} [Field F] {n : ℕ}
    (v : Fin n → F) (last : Fin n) (hnz : v last ≠ 0)
    (above : ∀ j : Fin n, last.val < j.val → v j = 0) :
    (b1RowPolynomial v).natDegree = last.val ∧
    polynomialCoefficients (b1RowPolynomial v) =
      List.ofFn (fun j : Fin (last.val+1) ↦ v ⟨j.val, by omega⟩) := by
  have hd : (b1RowPolynomial v).natDegree = last.val := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      by_cases h : j < n
      · exact (b1RowPolynomial_coeff v ⟨j,h⟩).trans (above ⟨j,h⟩ hj)
      · exact b1RowPolynomial_coeff_outside v (Nat.le_of_not_gt h)
    · simpa only [b1RowPolynomial_coeff] using hnz
  refine ⟨hd, ?_⟩
  unfold polynomialCoefficients
  apply List.ext_getElem
  · simp only [List.length_ofFn, hd]
  · intro i hi _
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have hin : i < n := by simp only [List.length_ofFn, hd] at hi; omega
    exact b1RowPolynomial_coeff v ⟨i,hin⟩

theorem b1LinearBasisOutput {F : Type*} [Field F] [Fintype F] {f : F[X]}
    (hf : f.Monic) (hdegree : f.natDegree = 1) :
    BasisOutput f (⟨[1,1],[1]⟩ : FieldRAM.Output F) := by
  let v := Pi.basisFun F (Fin f.natDegree)
  have idx (i : Fin f.natDegree) : i.val = 0 := by have := i.isLt; omega
  have hmatrix : matrixQ f = 0 := by
    ext i j
    simp [matrixQ, idx i]
  have hspan : Submodule.span F (Set.range v) = LinearMap.ker (matrixQ f).vecMulLinear := by
    rw [Module.Basis.span_eq, hmatrix]
    ext w
    simp
  have row (i : Fin f.natDegree) : b1RowPolynomial (v i) = 1 := by
    unfold b1RowPolynomial
    rw [Finset.sum_eq_single i]
    · simp [v, Pi.basisFun_apply, idx i]
    · intro j _ hji
      simp [v, Pi.basisFun_apply, Ne.symm hji]
    · simp
  apply b1BasisOutput_of_rows hf v v.linearIndependent hspan
  · simp only [row, Polynomial.natDegree_one, zero_add, List.ofFn_const, hdegree]
    rfl
  · simp only [row, List.ofFn_const, hdegree]
    simp [polynomialCoefficients, List.ofFn_succ]

end ANTLocal.Ch20.Berlekamp
