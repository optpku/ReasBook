/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.MaskLaw
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Residues
public import Mathlib.Algebra.CharP.CharAndCard

@[expose] public section

namespace ANTLocal.Ch20.EqualDegreeOutput

open ANTLocal.Ch20 Polynomial
open scoped Classical ENNReal BigOperators

theorem uniform_map_equiv {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (e : A ≃ B) :
    (PMF.uniformOfFintype A).map e = PMF.uniformOfFintype B := by
  apply uniform_map_of_equal_fibers _ 1
  intro b
  have single : Finset.univ.filter (fun a : A => e a = b) = {e.symm b} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      exact e.injective (h.trans (e.apply_symm_apply b).symm)
    · rintro rfl
      exact e.apply_symm_apply b
  rw [single, Finset.card_singleton]

theorem mk_binaryTracePolynomial_comp {F : Type*} [Field F] (p a : F[X]) [Fact (Irreducible p)] (w k : ℕ) :
    AdjoinRoot.mk p ((binaryTracePolynomial (F := F) w k).comp a) =
      (binaryTracePolynomial (F := AdjoinRoot p) (w*k) 1).eval (AdjoinRoot.mk p a) := by
  simp [binaryTracePolynomial, sum_comp, X_pow_comp, eval_finset_sum]

noncomputable def sourceTraceMask {I : Type*} {F : Type*} [Field F]
    (g : F[X]) (p : I → F[X]) (w k : ℕ) (a : Fin g.natDegree → F) (i : I) : Bool :=
  decide ((p i) ∣ (binaryTracePolynomial (F := F) w k).comp (ANTLocal.Ch18.boundedPolynomial a))

theorem sampledTraceMask_uniform {I : Type*} [Fintype I] [DecidableEq I]
    {F : Type*} [Field F] [Fintype F] (w k : ℕ)
    (wpos : 0 < w) (kpos : 0 < k) (card : Fintype.card F = 2^w)
    (p : I → F[X]) (mon : ∀ i, (p i).Monic) (irr : ∀ i, Irreducible (p i))
    (deg : ∀ i, (p i).natDegree = k)
    (cop : Pairwise fun i j => IsCoprime (p i) (p j)) :
    (PMF.uniformOfFintype (Fin (∏ i,p i).natDegree → F)).map
        (sourceTraceMask (∏ i,p i) p w k) = PMF.uniformOfFintype (I → Bool) := by
  classical
  let E i := AdjoinRoot (p i)
  letI fieldE (i : I) : Field (E i) := letI : Fact (Irreducible (p i)) := ⟨irr i⟩
                                     inferInstanceAs (Field (AdjoinRoot (p i)))
  letI finiteE (i : I) : Fintype (E i) := residueFintype (mon i)
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI charE (i : I) : CharP (E i) 2 := charP_of_card_eq_prime_pow (by
    change @Fintype.card (AdjoinRoot (p i)) (residueFintype (mon i)) = 2^(w*k)
    rw [residueFintype_card,card,deg,pow_mul])
  have cardE (i : I) : Fintype.card (E i) = 2^(w*k) := by
    change @Fintype.card (AdjoinRoot (p i)) (residueFintype (mon i)) = 2^(w*k)
    rw [residueFintype_card,card,deg,pow_mul]
  let e := sampledResiduesEquiv p mon cop
  let mask (x : ∀ i, E i) (i : I) := absoluteTraceBit (w*k) (x i)
  let flipBool : Bool ≃ Bool :=
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by cases x <;> rfl }
  let flip : (I → Bool) ≃ (I → Bool) :=
    Equiv.piCongrRight (fun _ => flipBool)
  have echart :
      sourceTraceMask (∏ i,p i) p w k = (flip ∘ mask) ∘ e := by
    funext a i
    have ff : sourceTraceMask (∏ i,p i) p w k a i = true ↔
        absoluteTraceBit (w*k) (e a i) = false := by
      rw [absoluteTraceBit_false_iff (w*k) (cardE i)]
      change decide (p i ∣ (binaryTracePolynomial (F := F) w k).comp
        (ANTLocal.Ch18.boundedPolynomial a)) = true ↔ _
      rw [decide_eq_true_eq, ← AdjoinRoot.mk_eq_zero, sampledResiduesEquiv_apply]
      letI : Fact (Irreducible (p i)) := ⟨irr i⟩
      rw [mk_binaryTracePolynomial_comp]
    change _ = !absoluteTraceBit (w*k) (e a i)
    cases h : absoluteTraceBit (w*k) (e a i) <;> simp_all
  rw [echart, ← PMF.map_comp, uniform_map_equiv, ← PMF.map_comp,
      absoluteTraceMask_uniform (fun _ => w*k) (fun _ => Nat.mul_pos wpos kpos) cardE,
      uniform_map_equiv]

end ANTLocal.Ch20.EqualDegreeOutput
end
