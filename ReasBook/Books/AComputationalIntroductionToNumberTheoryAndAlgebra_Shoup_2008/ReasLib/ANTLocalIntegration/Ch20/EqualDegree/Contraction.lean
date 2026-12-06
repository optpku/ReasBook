/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Moment

@[expose] public section

namespace ANTLocal.Ch20.EqualDegreeOutput

open ANTLocal.Ch20 Polynomial
open scoped Classical BigOperators ENNReal

/-- The genuine GCD and quotient have the degrees dictated by the uniform
trace mask. The arithmetic tape may return any congruent reduced trace. -/
theorem reducedSplitWeight_eq_mask {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (p : Fin n → F[X]) (w k : ℕ)
    (mon : ∀ i, (p i).Monic) (irr : ∀ i, Irreducible (p i))
    (deg : ∀ i, (p i).natDegree = k)
    (cop : Pairwise fun i j => IsCoprime (p i) (p j))
    (a : Fin (∏ i,p i).natDegree → F) (v : F[X])
    (reduced : (∏ i,p i) ∣
      (binaryTracePolynomial (F := F) w k).comp (ANTLocal.Ch18.boundedPolynomial a) - v) :
    (monicGCD v (∏ i,p i)).natDegree^2 +
      ((∏ i,p i)/monicGCD v (∏ i,p i)).natDegree^2 =
      maskDegreeWeight k (sourceTraceMask (∏ i,p i) p w k a) := by
  classical
  let raw := (binaryTracePolynomial (F := F) w k).comp (ANTLocal.Ch18.boundedPolynomial a)
  let mask := sourceTraceMask (∏ i,p i) p w k a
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
theorem sampledSplit_contraction {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : F[X]) (k : ℕ) (hchar : ringChar F = 2)
    (monic : g.Monic) (squarefree : Squarefree g) (nonterminal : k < g.natDegree)
    (kpos : 0 < k) (each : ∀ f : F[X], Irreducible f → f ∣ g → f.natDegree = k)
    (v : (Fin g.natDegree → F) → F[X])
    (reduced : ∀ a, g ∣
      (binaryTracePolynomial (F := F) (Nat.size (Fintype.card F)-1) k).comp
        (ANTLocal.Ch18.boundedPolynomial a) - v a) :
    (∑ a : Fin g.natDegree → F, PMF.uniformOfFintype (Fin g.natDegree → F) a *
      (((monicGCD (v a) g).natDegree : ℝ≥0∞)^2 +
        ((g/monicGCD (v a) g).natDegree : ℝ≥0∞)^2)) ≤
    (3/4 : ℝ≥0∞) * (g.natDegree : ℝ≥0∞)^2 := by
  classical
  let w := Nat.size (Fintype.card F)-1
  obtain ⟨wpos, hcard⟩ := characteristicTwo_width hchar
  obtain ⟨n,p,two,eq,props,inj⟩ :=
    equalDegree_nonleaf_family g k monic squarefree nonterminal kpos each
  subst g
  let g : F[X] := ∏ i,p i
  have mon (i : Fin n) := (props i).1
  have irr (i : Fin n) := (props i).2.1
  have deg (i : Fin n) := (props i).2.2
  have cop := monic_irr_pairwise_coprime p mon irr inj
  have law := sampledTraceMask_uniform w k wpos kpos hcard p mon irr deg cop
  let μ := PMF.uniformOfFintype (Fin g.natDegree → F)
  let masks := sourceTraceMask g p w k
  let cost (m : Fin n → Bool) : ℝ≥0∞ := maskDegreeWeight k m
  have degree : g.natDegree = k*n := by
    simpa [g] using
      filtered_monic_prod_degree p (Finset.univ : Finset (Fin n)) k mon deg
  calc
    _ = ∑ a, μ a * cost (masks a) := by
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      dsimp [cost, masks]
      exact_mod_cast reducedSplitWeight_eq_mask p w k mon irr deg cop a (v a) (reduced a)
    _ = ∑ m, μ.map masks m * cost m := (sum_weighted_map μ masks cost).symm
    _ ≤ _ := by
      change (∑ m, ((PMF.uniformOfFintype (Fin g.natDegree → F)).map
        (sourceTraceMask g p w k)) m * cost m) ≤ (3/4 : ℝ≥0∞) * (g.natDegree : ℝ≥0∞)^2
      rw [show (PMF.uniformOfFintype (Fin g.natDegree → F)).map (sourceTraceMask g p w k) =
          PMF.uniformOfFintype (Fin n → Bool) from law]
      have bound := uniformMask_degree_weight k two
      rw [degree]
      exact bound

end ANTLocal.Ch20.EqualDegreeOutput
end
