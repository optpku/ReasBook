/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Factors
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_6_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Residues
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Selection

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial UniqueFactorizationMonoid
open Sampling
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem monic_of_factor_member {p f : F[X]}
    (mem : p ∈ normalizedFactors f) : p.Monic := by
  have nonzero := (irreducible_of_normalized_factor p mem).ne_zero
  have eq := congrArg Polynomial.leadingCoeff (normalize_normalized_factor p mem)
  rw [Polynomial.leadingCoeff_normalize] at eq
  exact eq.symm.trans (normalize_eq_one.mpr
    (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr nonzero)))

theorem monic_normalized_prod {f : F[X]} (h : f.Monic) :
    (normalizedFactors f).prod=f := by
  apply Polynomial.eq_of_monic_of_associated _ h (prod_normalizedFactors h.ne_zero)
  simpa using Polynomial.monic_multiset_prod_of_monic (normalizedFactors f) id
    (fun _ mem => monic_of_factor_member mem)

/-- A squarefree monic polynomial has a canonically indexed family of distinct
monic irreducibles. The factor-count equality to the basis dimension follows
from the same CRT as the probability law below. -/
theorem normalized_family (f : F[X]) (monic : f.Monic) (sf : Squarefree f) :
    ∃ p : Fin (normalizedFactors f).card → F[X],
      (∏ i,p i)=f ∧ (∀ i, (p i).Monic ∧ Irreducible (p i)) ∧
      Function.Injective p ∧ Pairwise (fun i j => IsCoprime (p i) (p j)) ∧
      (∀ q : F[X], q.Monic → Irreducible q → q ∣ f → ∃ i, p i=q) := by
  classical
  let l := (normalizedFactors f).toList
  have ln : l.length = (normalizedFactors f).card := by simp [l]
  let p' : Fin l.length → F[X] := l.get
  have nodup : l.Nodup := by
    apply Multiset.coe_nodup.mp
    simpa only [l,Multiset.coe_toList] using
      (squarefree_iff_nodup_normalizedFactors monic.ne_zero).mp sf
  have inject : Function.Injective p' := nodup.injective_get
  have facts (i : Fin l.length) : (p' i).Monic ∧ Irreducible (p' i) := by
    have mem := Multiset.mem_toList.mp (List.get_mem l i)
    exact ⟨monic_of_factor_member mem, irreducible_of_normalized_factor _ mem⟩
  have each (q : F[X]) (hm : q.Monic) (hi : Irreducible q) (hd : q ∣ f) : ∃ i, p' i=q := by
    have mem : q ∈ normalizedFactors f :=
      (mem_normalizedFactors_iff' monic.ne_zero).mpr ⟨hi,hm.normalize_eq_self,hd⟩
    exact List.mem_iff_get.mp (Multiset.mem_toList.mpr mem)
  have prod : (∏ i,p' i)=f := by
    change (∏ i : Fin l.length,l[i.val])=f
    rw [Fin.prod_univ_getElem]
    simpa only [l,Multiset.prod_toList] using monic_normalized_prod monic
  have cop : Pairwise (fun i j => IsCoprime (p' i) (p' j)) :=
    EqualDegreeOutput.monic_irr_pairwise_coprime p' (fun i => (facts i).1) (fun i => (facts i).2) inject
  rw [←ln]
  exact ⟨p',prod,facts,inject,cop,each⟩

/-- Restrict the CRT to the fixed subalgebra. The actual evaluation identity
specifies the equivalence, rather than an arbitrary bijection of finite sets. -/
theorem fixed_coordinates {ι : Type*} [Fintype ι] (p : ι → F[X])
    (irred : ∀ i, Irreducible (p i)) (cop : Pairwise (fun i j => IsCoprime (p i) (p j))) :
    ∃ e : (ι → F) ≃ fixedSubalgebra (∏ i,p i),
      ∀ (z : ι → F) i, EqualDegreeOutput.factorResidueEquiv p cop (e z).val i =
        algebraMap F (AdjoinRoot (p i)) (z i) := by
  classical
  letI (i : ι) : Fact (Irreducible (p i)) := ⟨irred i⟩
  let A := AdjoinRoot (∏ i,p i)
  let E := fun i => AdjoinRoot (p i)
  let crt : A ≃+* (∀ i,E i) := EqualDegreeOutput.factorResidueEquiv p cop
  let lift (z : ι → F) : A := crt.symm (fun i => algebraMap F (E i) (z i))
  have value (z : ι → F) i : crt (lift z) i = algebraMap F (E i) (z i) :=
    congrFun (crt.apply_symm_apply _) i
  have fixed (z : ι → F) : lift z ∈ fixedSubalgebra (∏ i,p i) := by
    change (lift z)^Fintype.card F=lift z
    apply crt.injective
    rw [map_pow]
    funext i
    change (crt (lift z) i)^Fintype.card F=crt (lift z) i
    rw [value,←map_pow,FiniteField.pow_card]
  let restrict (z : ι → F) : fixedSubalgebra (∏ i,p i) := ⟨lift z,fixed z⟩
  have bij : Function.Bijective restrict := by
    refine ⟨?_,?_⟩
    · intro a b eq
      have h : lift a = lift b := congrArg Subtype.val eq
      funext i
      exact (algebraMap F (E i)).injective (by rw [←value a i,←value b i,h])
    · intro x
      have poweq : (x.val : A)^Fintype.card F=x.val := x.property
      have point (i : ι) : (crt x.val i)^Fintype.card F=crt x.val i := by
        have eq := congrArg crt poweq
        rw [map_pow] at eq
        exact congrFun eq i
      choose z hz using fun i => (fixed_power_iff_constant F (E i) _).mp (point i)
      refine ⟨z,Subtype.ext (crt.injective ?_)⟩
      funext i
      exact (value z i).trans (hz i)
  exact ⟨Equiv.ofBijective restrict bij,value⟩

theorem basis_coordinates {ι : Type*} [Fintype ι] {r : ℕ} {f : F[X]} {g : Fin r → F[X]}
    (p : ι → F[X]) (product : (∏ i,p i)=f)
    (irred : ∀ i, Irreducible (p i)) (cop : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (basis : ValidBasis f g) :
    ∃ e : (Fin r → F) ≃ (ι → F), ∀ (a : Fin r → F) i,
      AdjoinRoot.mk (p i) (samplePolynomial g a) = algebraMap F (AdjoinRoot (p i)) (e a i) := by
  classical
  subst f
  obtain ⟨fixed,hfixed⟩ := fixed_coordinates p irred cop
  obtain ⟨b,hb⟩ := basis
  let e := b.equivFun.symm.toEquiv.trans fixed.symm
  refine ⟨e,fun a i => ?_⟩
  have term : (b.equivFun.symm a : AdjoinRoot (∏ j,p j)) =
      AdjoinRoot.mk (∏ j,p j) (samplePolynomial g a) := by
    rw [b.equivFun_symm_apply]
    simp [samplePolynomial,fun j => (hb j).2,Algebra.smul_def]
  have value := hfixed (e a) i
  change EqualDegreeOutput.factorResidueEquiv p cop (fixed (fixed.symm (b.equivFun.symm a))).val i = _ at value
  rw [fixed.apply_symm_apply,term,EqualDegreeOutput.factorResidueEquiv_mk] at value
  exact value

/-- The given basis dimension is the number of irreducible factors. -/
theorem basis_factor_count {r : ℕ} {f : F[X]} {g : Fin r → F[X]}
    (monic : f.Monic) (sf : Squarefree f) (basis : ValidBasis f g) :
    r=(normalizedFactors f).card := by
  obtain ⟨p,prod,good,_,cop,_⟩ := normalized_family f monic sf
  obtain ⟨e,_⟩ := basis_coordinates p prod (fun i => (good i).2) cop basis
  have counts := Fintype.card_congr e
  simp only [Fintype.card_fun,Fintype.card_fin] at counts
  exact Nat.pow_right_injective Fintype.one_lt_card counts

theorem BlockAgenda.finalSpec_of_basis {r : ℕ} {f : F[X]} {g : Fin r → F[X]}
    {parts : List F[X]} (h : BlockAgenda f parts) (monic : f.Monic) (sf : Squarefree f)
    (basis : ValidBasis f g) (length : parts.length=r) :
    CompleteFactorization f (packedOutput parts) :=
  h.finalSpec sf (length.trans (basis_factor_count monic sf basis))

end ANTLocal.Ch20.Berlekamp.B2Machine
end
