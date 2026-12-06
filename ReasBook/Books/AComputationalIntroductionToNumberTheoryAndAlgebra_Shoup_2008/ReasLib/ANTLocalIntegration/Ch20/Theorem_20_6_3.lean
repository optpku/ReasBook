/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2RoundTypes
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_6_4
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_6_2
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.PrintedTheorem_20_8
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2LocalGenerate
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2LocalReduce
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2LocalEvaluate
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2RoundCompute
import Mathlib.Tactic.Ring
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_6_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_1

/-! PDF page 560. This item includes the three costs in one B2 round,
the waiting time to the next split, the exact split count, and the coarse
and refined expected operation bounds from printed Theorem 20.11. -/
@[expose] public section
open scoped Classical ENNReal
open Polynomial ANTLocal.Computation ANTLocal.Ch20

namespace ANTLocal.Ch20.Berlekamp

theorem b2_partial_degree_budget {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (H : Finset F[X])
    (hf : f.Monic) (hp : 0 < f.natDegree) (hb : ValidBasis f g) (hH : B2PartialFactors f H) :
    (∑ h ∈ H, h.natDegree) = f.natDegree ∧ r ≤ f.natDegree ∧
      r*f.natDegree + f.natDegree*(∑ h ∈ H, h.natDegree) +
        Nat.size (Fintype.card F)*(∑ h ∈ H, h.natDegree^2) ≤
          (2+Nat.size (Fintype.card F))*f.natDegree^2 := by
  obtain ⟨prod, good, _⟩ := hH
  have sumDeg : (∑ h ∈ H, h.natDegree) = f.natDegree := by
    rw [← prod]
    exact (Polynomial.natDegree_prod_of_monic H id (fun a ha => (good a ha).1)).symm
  have rle : r ≤ f.natDegree := by
    obtain ⟨b, _⟩ := hb
    let ambient := AdjoinRoot.powerBasisAux' hf
    haveI : Module.Finite F (AdjoinRoot f) := Module.Finite.of_basis ambient
    have dim := LinearMap.finrank_le_finrank_of_injective
      (f := (fixedSubalgebra f).val.toLinearMap) Subtype.val_injective
    rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis ambient, Fintype.card_fin, Fintype.card_fin] at dim
    exact dim
  exact ⟨sumDeg,rle,per_iteration_degree_budget f r H rle sumDeg (Fintype.card F)⟩

/-- Genuine programs for the linear combination, modular reduction and M₁ evaluation. -/
theorem b2_local_programs :
    ∃ (generate reduce evaluate : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F],
        (∀ (r ell : ℕ) (g : Fin r → F[X]) (c : Fin r → F), 0 < ell →
          (∀ i, (g i).natDegree + 1 ≤ ell) →
          let input := polynomialInput [r,ell] (List.ofFn g)
          ∃ out : FieldRAM.Output F, polynomialOutput out (samplePolynomial g c) ∧
            ANTLocal.Ch17.Fast.OperationsWithin generate
              ⟨input.naturals, List.ofFn c ++ input.fields⟩ out (C*r*ell)) ∧
        (∀ (ell : ℕ) (g h : F[X]), g.natDegree+1 ≤ ell → h.Monic → 0 < h.natDegree →
          ∃ out : FieldRAM.Output F, polynomialOutput out (g %ₘ h) ∧
            ANTLocal.Ch17.Fast.OperationsWithin reduce (polynomialInput [ell] [g,h])
              out (C*ell*h.natDegree)) ∧
        (∀ h beta : F[X], h.Monic → 0 < h.natDegree → beta.degree < h.degree →
          ∃ out : FieldRAM.Output F, polynomialOutput out (((splitter F).comp beta) %ₘ h) ∧
            ANTLocal.Ch17.Fast.OperationsWithin evaluate
              (polynomialInput [Fintype.card F] [h,beta]) out
              (C*h.natDegree^2*Nat.size (Fintype.card F))) := by
  refine ⟨LocalGenerate.program,LocalReduction.code,LocalEvaluate.evaluate,9,by decide,?_⟩
  intro F _ _
  refine ⟨?_,LocalReduction.computes,LocalEvaluate.evaluate_correct⟩
  intro r ell g c pos widths
  obtain ⟨out,decoded,fuel,ops,space,ran,charge⟩ := LocalGenerate.correct r ell g c pos widths
  refine ⟨out,decoded,fuel,ops,space,ran,charge.trans ?_⟩
  gcongr <;> norm_num

/-- A finite field program implements one complete B2 refinement. The three
terms are upper budgets for arithmetic in the program, including the gcds. -/
theorem b2_round_field_program :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (r : ℕ) (f : F[X])
        (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X]),
        f.Monic → Squarefree f → 0 < f.natDegree → ValidBasis f g → B2PartialFactors f H →
        ∃ (out : FieldRAM.Output F) (result : List F[X]),
          result.Nodup ∧ result.toFinset = b2Iteration (samplePolynomial g c) H ∧
          factorizationOutput out (result.map fun h ↦ (h,1)) ∧
          FieldRAM.ComputesWithWorkspace code (b2RoundInput f g c H) out
            (C*(r*f.natDegree + f.natDegree*(∑ h ∈ H, h.natDegree) +
              Nat.size (Fintype.card F)*(∑ h ∈ H, h.natDegree^2)))
            (C*(f.natDegree+1)^2) := by
  refine ⟨RoundProgram.program,520,by decide,?_⟩
  intro F _ _ r f g c H
  exact RoundProgram.computes r f g c H

/-- A fresh independent uniform coefficient vector is drawn each round. On
all failures the block family stays H, so no-progress for n rounds is exactly
the intersection of the n failure events at H. -/
noncomputable def b2WaitingTail {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (g : Fin r → F[X]) (H : Finset F[X]) (n : ℕ) : ℚ :=
  ((Finset.univ.filter fun draws : Fin n → Fin r → F ↦
    ∀ t, b2Iteration (samplePolynomial g (draws t)) H = H).card : ℚ) /
      (Fintype.card F : ℚ)^(r*n)

noncomputable def b2ExpectedWait {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (g : Fin r → F[X]) (H : Finset F[X]) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (b2WaitingTail g H n : ℝ)

theorem b2_wait_for_nontrivial_split {F : Type*} [Field F] [Fintype F]
    {r : ℕ} (f : F[X]) (g : Fin r → F[X]) (H : Finset F[X])
    (hf : f.Monic) (hs : Squarefree f) (hp : 0 < f.natDegree) (hb : ValidBasis f g)
    (hH : B2PartialFactors f H) (ha : H.card < r) :
    (∀ n : ℕ, b2WaitingTail g H n = (b2WaitingTail g H 1)^n) ∧
      b2WaitingTail g H 1 ≤ 5/9 ∧ b2ExpectedWait g H ≤ 9/4 := by
  classical
  let fail : (Fin r → F) → Prop := fun c => b2Iteration (samplePolynomial g c) H = H
  let M := Fintype.card {c : Fin r → F // fail c}
  let q := Fintype.card F
  let d := (M : ℚ) / (q : ℚ)^r
  have law (n : ℕ) : b2WaitingTail g H n = d^n := by
    let e : {a : Fin n → Fin r → F // ∀ t, fail (a t)} ≃
        (Fin n → {c : Fin r → F // fail c}) :=
      { toFun a t := ⟨a.val t, a.property t⟩
        invFun a := ⟨fun t => (a t).val, fun t => (a t).property⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    have card : (Finset.univ.filter fun a : Fin n → Fin r → F => ∀ t, fail (a t)).card = M^n := by
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,Fintype.card_fin]
    change ((Finset.univ.filter fun a : Fin n → Fin r → F => ∀ t, fail (a t)).card : ℚ) /
      (q:ℚ)^(r*n) = d^n
    rw [card, Nat.cast_pow, pow_mul, ← div_pow]
  have law1 : b2WaitingTail g H 1 = d := by simpa using law 1
  have dq0 : 0 ≤ d := by unfold d; positivity
  have cast_bound : ((5/9:ℚ):ℝ) = 5/9 := by norm_num
  have bound : d ≤ 5/9 := by
    open ANTLocal.Ch20.Proposal.TrialAccounting in
    have main : mean (PMF.uniformOfFintype (Fin r → F)) (fun c => if fail c then 1 else 0) ≤ (5/9:ℝ≥0∞) := by
      obtain ⟨prod, good, cop⟩ := hH
      let agenda : B2Machine.BlockAgenda f H.toList :=
        ⟨by simpa using prod, fun p hp => ⟨(good p (Finset.mem_toList.mp hp)).1,
          (good p (Finset.mem_toList.mp hp)).2.2⟩⟩
      obtain ⟨b, hbH, composite⟩ := agenda.reducible_slot hf hs hb (by simpa using ha)
      have bH := Finset.mem_toList.mp hbH
      obtain ⟨bm, bp⟩ := agenda.positive b hbH
      let v := fun c : Fin r → F => (splitter F).comp (samplePolynomial g c)
      let proper : (Fin r → F) → Prop := fun c =>
        0 < (monicGCD (v c) b).natDegree ∧ 0 < (b/monicGCD (v c) b).natDegree
      have fails_not_proper (c : Fin r → F) (hfail : fail c) : ¬ proper c := by
        intro hp
        let g' := monicGCD (v c) b
        have g1 : g' ≠ 1 := by
          intro hz
          have hd : 0 < g'.natDegree := hp.1
          simp [hz] at hd
        have gb : g' ≠ b := by
          intro hz
          have hd : 0 < (b/g').natDegree := hp.2
          simp [hz, EuclideanDomain.div_self bm.ne_zero] at hd
        have test : monicGCD ((((splitter F).comp ((samplePolynomial g c)%ₘb)))%ₘb) b = g' :=
          B2Machine.reduced_test_monicGCD b (samplePolynomial g c) (splitter F) bm
        have gmem : g' ∈ b2Iteration (samplePolynomial g c) H := by
          unfold b2Iteration
          apply Finset.mem_biUnion.mpr
          refine ⟨b,bH,?_⟩
          dsimp only
          rw [test, if_neg (not_or_intro g1 gb)]
          simp
        change b2Iteration (samplePolynomial g c) H = H at hfail
        have own := (Refinement.b2_round_preserves_partition (samplePolynomial g c) f H prod good cop).2.2.2.2 g' gmem
        have dvd : g' ∣ b := ((ANTLocal.Ch20.EqualDegreeOutput.monicGCD_spec (v c) b bm).2 g').mp dvd_rfl |>.2
        exact gb ((own.unique ⟨bH,dvd⟩ ⟨hfail ▸ gmem,dvd_rfl⟩).symm)
      have slow := B2Machine.reducible_failure_mean hf hs hb bm bp (agenda.dvd hbH) composite
        v (fun _ => by simp [v])
      refine (mean_mono_support _ (g := fun c => if proper c then (0:ℝ≥0∞) else 1) ?_).trans slow
      intro c _
      by_cases p : fail c
      · simp [p,fails_not_proper c p]
      · simp [p]
    have m_eq : ANTLocal.Ch20.Proposal.TrialAccounting.mean (PMF.uniformOfFintype (Fin r → F))
        (fun c => if fail c then 1 else 0) = ENNReal.ofReal (d:ℝ) := by
      unfold ANTLocal.Ch20.Proposal.TrialAccounting.mean
      simp only [tsum_fintype, PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [← Fintype.card_subtype]
      change (M:ℝ≥0∞)*(Fintype.card (Fin r → F):ℝ≥0∞)⁻¹ = _
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← div_eq_mul_inv, d,
        Rat.cast_div, Rat.cast_natCast, Rat.cast_pow]
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (Nat.cast_nonneg q), ENNReal.ofReal_natCast]
    rw [m_eq] at main
    have hreal : (d:ℝ) ≤ 5/9 := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity : (0:ℝ) ≤ 5/9)).mp ?_
      simpa [ENNReal.ofReal_div_of_pos] using main
    exact Rat.cast_le.mp (cast_bound.symm ▸ hreal)
  refine ⟨fun n => by rw [law,law1], law1 ▸ bound, ?_⟩
  have qle : ENNReal.ofReal (d:ℝ) ≤ 5/9 := by
    have hh : (d:ℝ) ≤ 5/9 := cast_bound ▸ Rat.cast_mono (K := ℝ) bound
    simpa [ENNReal.ofReal_div_of_pos] using ENNReal.ofReal_le_ofReal hh
  have nq : (0:ℝ) ≤ (d:ℝ) := by exact_mod_cast dq0
  apply ANTLocal.Ch20.PrintedTheorem_20_8.pair_survival_sum_le
  · simp [law, ENNReal.ofReal_one]
  · intro n
    simp only [law, Rat.cast_pow, ENNReal.ofReal_pow nq, pow_succ']
    rw [Rat.cast_mul, Rat.cast_pow, ENNReal.ofReal_mul nq, ENNReal.ofReal_pow nq]
    exact mul_le_mul_left qle _

end ANTLocal.Ch20.Berlekamp

namespace EdFComplexity
open ANTLocal.Ch20.Berlekamp

/-- Each split increases the block count by one, including when several
blocks split in one round. Start with one block and finish with r. -/
theorem splitCount_spec {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (draws : ℕ → Fin r → F) (n : ℕ)
    (hf : f.Monic) (hs : Squarefree f) (hp : 0 < f.natDegree) (hb : ValidBasis f g)
    (hDone : (b2Trace f g draws n).card = r) :
    (∑ t ∈ Finset.range n, ((b2Trace f g draws (t+1)).card - (b2Trace f g draws t).card))
      = r-1 := by
  have mono (m : ℕ) : (b2Trace f g draws m).card ≤ (b2Trace f g draws (m+1)).card := by
    obtain ⟨prod, good, cop⟩ :=
      ANTLocal.Ch20.Berlekamp.Refinement.b2_trace_partition f g hf hs hp draws m
    rw [b2Trace]
    split
    · exact (ANTLocal.Ch20.Berlekamp.Refinement.b2_round_preserves_partition
        (samplePolynomial g (draws m)) f (b2Trace f g draws m) prod good cop).2.1
    · exact le_rfl
  have telescope (m : ℕ) :
      (∑ t ∈ Finset.range m, ((b2Trace f g draws (t+1)).card -
        (b2Trace f g draws t).card)) + 1 = (b2Trace f g draws m).card := by
    induction m with
    | zero => simp [b2Trace]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have step := mono m
      omega
  have hn := telescope n
  rw [hDone] at hn
  omega

private theorem b2_with_split_bound {F : Type*} [Field F] [Fintype F]
    (r : ℕ) (f : F[X]) (g : Fin r → F[X])
    (hr : 2 ≤ r) (hm : f.Monic) (hs : Squarefree f)
    (hp : 0 < f.natDegree) (hb : ValidBasis f g) :
    CountedRandomFieldRAM.LasVegasWithin B2Machine.b2Tape
      (polynomialInput [Fintype.card F,r] (f :: List.ofFn g)) (CompleteFactorization f)
      (2048*(r-1)*f.natDegree^2*Nat.size (Fintype.card F))
      (2048*(f.natDegree+1)^2) := by
  have qpos : 1 ≤ Nat.size (Fintype.card F) := Nat.size_pos.mpr Fintype.card_pos
  have nbound :
      1024*max 1 r*f.natDegree^2*max 1 (Nat.size (Fintype.card F)) ≤
        2048*(r-1)*f.natDegree^2*Nat.size (Fintype.card F) := by
    rw [max_eq_right (show 1 ≤ r by omega), max_eq_right qpos]
    calc
      _ ≤ 1024*(2*(r-1))*f.natDegree^2*Nat.size (Fintype.card F) := by gcongr; omega
      _ = _ := by ring
  have bound : (1024:ℝ≥0∞)*max 1 r*f.natDegree^2*max 1 (Nat.size (Fintype.card F)) ≤
      (2048:ℝ≥0∞)*(r-1:ℕ)*f.natDegree^2*Nat.size (Fintype.card F) := by exact_mod_cast nbound
  obtain ⟨⟨hterm, hcorrect, hcost, hspace⟩, hcount⟩ := B2Machine.b2Tape_correct r f g hm hs hp hb
  refine ⟨⟨hterm,hcorrect, hcost.trans ?_, ?_⟩,hcount.trans ?_⟩
  · simpa only [ENNReal.natCast_sub, Nat.cast_one] using bound
  · intro fuel s hrun
    refine (hspace fuel s hrun).trans ?_
    gcongr
    decide
  · simpa only [ENNReal.natCast_sub, Nat.cast_one] using bound

/-- The crude bound in terms of the number of actual splits, for r≥2. -/
theorem b2Stage2SplitTotal_isBigO :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (r : ℕ) (f : F[X]) (g : Fin r → F[X]),
        2 ≤ r → f.Monic → Squarefree f → 0 < f.natDegree → ValidBasis f g →
          RandomFieldRAM.LasVegasWithin code
            (polynomialInput [Fintype.card F,r] (f :: List.ofFn g)) (CompleteFactorization f)
            (C*(r-1)*f.natDegree^2*Nat.size (Fintype.card F))
            (C*(f.natDegree+1)^2) := by
  refine ⟨B2Machine.b2Tape,2048,by decide,?_⟩
  intro F _ _ r f g hr hm hs hp hb
  exact (b2_with_split_bound r f g hr hm hs hp hb).1


/-- Includes the source charge of one field operation per random draw. -/
theorem b2Stage2SplitTotal_isBigO_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (r : ℕ) (f : F[X]) (g : Fin r → F[X]),
        2 ≤ r → f.Monic → Squarefree f → 0 < f.natDegree → ValidBasis f g →
          CountedRandomFieldRAM.LasVegasWithin code
            (polynomialInput [Fintype.card F,r] (f :: List.ofFn g)) (CompleteFactorization f)
            (C*(r-1)*f.natDegree^2*Nat.size (Fintype.card F))
            (C*(f.natDegree+1)^2) := by
  exact ⟨B2Machine.b2Tape,2048,by decide,fun F _ _ => b2_with_split_bound⟩

theorem b2Stage2CrudeCost_isBigO :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (r : ℕ) (f : F[X]) (g : Fin r → F[X]),
        f.Monic → Squarefree f → 0 < f.natDegree → ValidBasis f g →
          RandomFieldRAM.LasVegasWithin code
            (polynomialInput [Fintype.card F,r] (f :: List.ofFn g)) (CompleteFactorization f)
            (C*max 1 r*f.natDegree^2*max 1 (Nat.size (Fintype.card F)))
            (C*(f.natDegree+1)^2) := ANTLocal.Ch20.Berlekamp.crude_b2_expected_cost


/-- The bound includes one unit per random draw. -/
theorem b2Stage2CrudeCost_isBigO_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (r : ℕ) (f : F[X]) (g : Fin r → F[X]),
        f.Monic → Squarefree f → 0 < f.natDegree → ValidBasis f g →
          CountedRandomFieldRAM.LasVegasWithin code
            (polynomialInput [Fintype.card F,r] (f :: List.ofFn g)) (CompleteFactorization f)
            (C*max 1 r*f.natDegree^2*max 1 (Nat.size (Fintype.card F)))
            (C*(f.natDegree+1)^2) := ANTLocal.Ch20.Berlekamp.crude_b2_expected_cost_counted
theorem b2Stage2CostExpected_isBigO :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (r : ℕ) (f : F[X]) (g : Fin r → F[X]),
        f.Monic → Squarefree f → 0 < f.natDegree → ValidBasis f g →
          RandomFieldRAM.LasVegasWithin code
            (polynomialInput [Fintype.card F,r] (f :: List.ofFn g)) (CompleteFactorization f)
            (C*max 1 (Nat.size r)*f.natDegree^2*max 1 (Nat.size (Fintype.card F)))
            (C*(f.natDegree+1)^2) := refined_b2_expected_cost


/-- The bound includes one unit per random draw. -/
theorem b2Stage2CostExpected_isBigO_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (r : ℕ) (f : F[X]) (g : Fin r → F[X]),
        f.Monic → Squarefree f → 0 < f.natDegree → ValidBasis f g →
          CountedRandomFieldRAM.LasVegasWithin code
            (polynomialInput [Fintype.card F,r] (f :: List.ofFn g)) (CompleteFactorization f)
            (C*max 1 (Nat.size r)*f.natDegree^2*max 1 (Nat.size (Fintype.card F)))
            (C*(f.natDegree+1)^2) := refined_b2_expected_cost_counted
end EdFComplexity
