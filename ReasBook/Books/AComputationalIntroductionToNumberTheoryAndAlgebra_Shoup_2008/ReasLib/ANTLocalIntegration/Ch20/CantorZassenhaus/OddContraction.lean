/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddMeasure
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddExponent
import Mathlib.Tactic

@[expose] public section

namespace ANTLocal.Ch20.CantorZassenhaus

open ANTLocal.Ch20 Polynomial EqualDegreeOutput
open scoped Classical BigOperators ENNReal

noncomputable def oddMask {F : Type*} [Field F] {n : ℕ} (g : F[X]) (p : Fin n → F[X]) (q k : ℕ) (a : Fin g.natDegree → F) (i : Fin n) := decide (p i ∣ (ANTLocal.Ch18.boundedPolynomial a)^oddExponent q k-1)

/-- The genuine GCD and quotient have the degrees dictated by the odd
Euler split mask. The arithmetic tape may return any congruent reduced operand. -/
theorem oddWeight_eq_mask {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (p : Fin n → F[X]) (q k : ℕ)
    (mon : ∀ i, (p i).Monic) (irr : ∀ i, Irreducible (p i))
    (deg : ∀ i, (p i).natDegree = k)
    (cop : Pairwise fun i j => IsCoprime (p i) (p j))
    (a : Fin (∏ i,p i).natDegree → F) (v : F[X])
    (reduced : (∏ i,p i) ∣
      (ANTLocal.Ch18.boundedPolynomial a)^oddExponent q k-1 - v) :
    (monicGCD v (∏ i,p i)).natDegree^2 +
      ((∏ i,p i)/monicGCD v (∏ i,p i)).natDegree^2 =
      maskDegreeWeight k (oddMask (∏ i,p i) p q k a) := by
  classical
  let raw := (ANTLocal.Ch18.boundedPolynomial a)^oddExponent q k-1
  let mask := oddMask (∏ i,p i) p q k a
  have matchMask (i : Fin n) : mask i = true ↔ p i ∣ v := by
    change decide (p i ∣ raw) = true ↔ _
    simpa only [decide_eq_true_eq] using
      (selectedDivisor_iff_of_remainder p raw v reduced i).symm
  have matchT : (Finset.univ.filter (fun i => p i ∣ v)).card = trueCount mask := by
    unfold trueCount
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (matchMask i).symm
  have matchF : (Finset.univ.filter (fun i => ¬p i ∣ v)).card = falseCount mask := by
    unfold falseCount
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (not_congr (matchMask i)).symm
  obtain ⟨eqT,eqF⟩ := monicGCD_filter_degrees p v k mon irr deg cop
  rw [eqT,eqF,matchT,matchF]
  rfl

/-- Expected squared degrees of the actual GCD and exact quotient from the
uniform coefficient sample. This is the local amortized drop. -/
theorem odd_contraction {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : F[X]) (k : ℕ) (hchar : 2 < ringChar F)
    (monic : g.Monic) (squarefree : Squarefree g) (nonterminal : k < g.natDegree)
    (kpos : 0 < k) (each : ∀ f : F[X], Irreducible f → f ∣ g → f.natDegree = k)
    (v : (Fin g.natDegree → F) → F[X])
    (reduced : ∀ a, g ∣
      (ANTLocal.Ch18.boundedPolynomial a)^oddExponent (Fintype.card F) k-1 - v a) :
    (∑ a : Fin g.natDegree → F, PMF.uniformOfFintype (Fin g.natDegree → F) a *
      (((monicGCD (v a) g).natDegree : ℝ≥0∞)^2 +
        ((g/monicGCD (v a) g).natDegree : ℝ≥0∞)^2)) ≤
    (5/6 : ℝ≥0∞) * (g.natDegree : ℝ≥0∞)^2 := by
  classical
  let q := Fintype.card F
  obtain ⟨n,p,two,eq,props,inj⟩ :=
    equalDegree_nonleaf_family g k monic squarefree nonterminal kpos each
  subst g
  let g : F[X] := ∏ i,p i
  have mon (i : Fin n) := (props i).1
  have irr (i : Fin n) := (props i).2.1
  have deg (i : Fin n) := (props i).2.2
  have cop := monic_irr_pairwise_coprime p mon irr inj
  let E (i : Fin n) := AdjoinRoot (p i)
  letI fieldE (i : Fin n) : Field (E i) := letI : Fact (Irreducible (p i)) := ⟨irr i⟩
                                           inferInstanceAs (Field (AdjoinRoot (p i)))
  letI finiteE (i : Fin n) : Fintype (E i) := residueFintype (mon i)
  have cardE (i : Fin n) : Fintype.card (E i)=q^k := by
    change @Fintype.card (AdjoinRoot (p i)) (residueFintype (mon i))=q^k
    rw [residueFintype_card,deg]
  have charE (i : Fin n) : 2<ringChar (E i) := by
    letI : Fact (Irreducible (p i)) := ⟨irr i⟩
    haveI : CharP (AdjoinRoot (p i)) (ringChar F) :=
      charP_of_injective_ringHom (algebraMap F (AdjoinRoot (p i))).injective _
    rw [ringChar.eq (AdjoinRoot (p i)) (ringChar F)]
    exact hchar
  let e := sampledResiduesEquiv p mon cop
  let μ := PMF.uniformOfFintype (Fin g.natDegree → F)
  let cost (x : ∀ i,E i) : ℝ≥0∞ := maskDegreeWeight k (fun i ↦ oddBit (x i))
  have chart (a : Fin g.natDegree → F) : oddMask g p q k a = fun i ↦ oddBit (e a i) := by
    funext i
    unfold oddBit oddMask OddCharacteristicRetry.oddSplitter
    apply decide_eq_decide.mpr
    rw [←AdjoinRoot.mk_eq_zero,sampledResiduesEquiv_apply,cardE]
    letI : Fact (Irreducible (p i)) := ⟨irr i⟩
    change AdjoinRoot.mk (p i) (_^_ - 1) = 0 ↔ _
    simp only [map_sub,map_pow,map_one,oddExponent]
  have degree : g.natDegree = k*n := by
    simpa [g] using
      filtered_monic_prod_degree p (Finset.univ : Finset (Fin n)) k mon deg
  calc
    _ = ∑ a, μ a * cost (e a) := by
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      dsimp only [cost]
      rw [←chart]
      exact_mod_cast oddWeight_eq_mask p q k mon irr deg cop a (v a) (reduced a)
    _ = ∑ x, (μ.map e) x * cost x := (sum_weighted_map μ e cost).symm
    _ ≤ _ := by
      rw [show μ.map e = PMF.uniformOfFintype (∀ i,E i) from uniform_map_equiv e, degree]
      exact odd_residue_moment k two E charE

end ANTLocal.Ch20.CantorZassenhaus
end
