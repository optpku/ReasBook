/-
Authors: Yankun Wang
-/

module
import Mathlib.Data.Nat.Size
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_2
public import Mathlib.Probability.Distributions.Uniform
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_6_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.Berlekamp




theorem per_iteration_degree_budget {F : Type*} [Field F] (f : F[X]) (r : ℕ)
    (H : Finset F[X]) (hr : r≤f.natDegree)
    (hdeg : ∑ h∈H, h.natDegree=f.natDegree) (q : ℕ) :
    r*f.natDegree+f.natDegree*(∑ h∈H,h.natDegree)+
      Nat.size q*(∑ h∈H,h.natDegree^2) ≤
        (2+Nat.size q)*f.natDegree^2 := by
          have hs : (∑ h ∈ H, h.natDegree ^ 2) ≤ f.natDegree * (∑ h ∈ H, h.natDegree) := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro h hh
            rw [pow_two]
            apply Nat.mul_le_mul_right
            exact (Finset.single_le_sum (f := fun g : F[X] ↦ g.natDegree) (fun _ _ ↦ Nat.zero_le _) hh).trans_eq hdeg
          rw [hdeg] at hs ⊢
          nlinarith only [Nat.mul_le_mul_right f.natDegree hr, Nat.mul_le_mul_left (Nat.size q) hs]
end ANTLocal.Ch20.Berlekamp

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Refinement
open Polynomial ANTLocal.Ch20

variable {F : Type*} [Field F]

/-- An actual Berlekamp B2 round preserves the factor partition, and
each resulting factor belongs to a unique old block. -/
theorem b2_round_preserves_partition [Fintype F] (v f : F[X]) (H : Finset F[X])
    (prod : (∏ h ∈ H,h)=f)
    (good : ∀ h ∈ H, h.Monic ∧ Squarefree h ∧ 0<h.natDegree)
    (cop : ∀ a∈H, ∀ b∈H, a≠b → IsCoprime a b) :
    let K := b2Iteration v H
    (∏ h ∈ K,h)=f ∧ H.card ≤ K.card ∧
      (∀ h∈K, h.Monic ∧ Squarefree h ∧ 0<h.natDegree) ∧
      (∀ a∈K, ∀ b∈K, a≠b → IsCoprime a b) ∧
      (∀ h∈K, ∃! p, p∈H ∧ h∣p) := by
  classical
  let test := fun p : F[X] => ((splitter F).comp (v %ₘ p)) %ₘ p
  exact ANTLocal.Ch20.EqualDegreeOutput.split_partition test f H prod good cop

/-- Every completed round of the existing B2 loop preserves the factor
partition and the original polynomial, for every sequence of draws. -/
theorem b2_trace_partition [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (mf : f.Monic) (sf : Squarefree f) (df : 0 < f.natDegree)
    (draws : ℕ → Fin r → F) (n : ℕ) :
    let H := b2Trace f g draws n
    (∏ h∈H,h) = f ∧
      (∀ h∈H, h.Monic ∧ Squarefree h ∧ 0<h.natDegree) ∧
      (∀ a∈H, ∀ b∈H, a≠b → IsCoprime a b) := by
  classical
  induction n with
  | zero => simp [b2Trace,mf,sf,df]
  | succ n ih =>
    change _ at ih
    let H := b2Trace f g draws n
    obtain ⟨pr,all,cp⟩ := ih
    dsimp only
    rw [b2Trace]
    try dsimp only
    by_cases h : H.card<r
    · rw [if_pos h]
      have result := b2_round_preserves_partition (samplePolynomial g (draws n)) f H pr all cp
      exact ⟨result.1,result.2.2.1,result.2.2.2.1⟩
    · rw [if_neg h]
      exact ⟨pr,all,cp⟩

end ANTLocal.Ch20.Berlekamp.Refinement
end

@[expose] public section
open Polynomial
open ANTLocal.Ch20
open scoped Classical
namespace ANTLocal.Ch20.Berlekamp.Sampling

noncomputable section

section ConcreteBasis

variable {F : Type*} [Field F] [Fintype F]
variable {r : ℕ} {f : F[X]} {g : Fin r → F[X]}

/-- The sampled residue is the linear combination of the supplied basis vectors. -/
theorem mk_samplePolynomial_eq_sum
    (b : Module.Basis (Fin r) F (fixedPowerSubalgebra F (AdjoinRoot f)))
    (hg : ∀ i, AdjoinRoot.mk f (g i) = (b i : AdjoinRoot f))
    (c : Fin r → F) :
    AdjoinRoot.mk f (samplePolynomial g c) =
      ∑ i, c i • (b i : AdjoinRoot f) := by
  classical
  simp [samplePolynomial, hg, Algebra.smul_def]

private theorem mk_samplePolynomial_eq_basis_sum
    (b : Module.Basis (Fin r) F (fixedPowerSubalgebra F (AdjoinRoot f)))
    (hg : ∀ i, AdjoinRoot.mk f (g i) = (b i : AdjoinRoot f))
    (c : Fin r → F) :
    AdjoinRoot.mk f (samplePolynomial g c) =
      ((∑ i, c i • b i : (fixedPowerSubalgebra F (AdjoinRoot f))) : AdjoinRoot f) := by
  simpa using mk_samplePolynomial_eq_sum b hg c

theorem mk_samplePolynomial_mem
    (hb : CheckedBasis f g) (c : Fin r → F) :
    AdjoinRoot.mk f (samplePolynomial g c) ∈ (fixedPowerSubalgebra F (AdjoinRoot f)) := by
  obtain ⟨b, hbg⟩ := hb
  rw [mk_samplePolynomial_eq_basis_sum b (fun i => (hbg i).2) c]
  exact (∑ i, c i • b i : (fixedPowerSubalgebra F (AdjoinRoot f))).property

/-- The actual sampled residue, regarded as an element of the fixed algebra. -/
def sampleElement (hb : CheckedBasis f g) (c : Fin r → F) :
    (fixedPowerSubalgebra F (AdjoinRoot f)) :=
  ⟨AdjoinRoot.mk f (samplePolynomial g c), mk_samplePolynomial_mem hb c⟩

@[simp]
private theorem coe_sampleElement (hb : CheckedBasis f g) (c : Fin r → F) :
    (sampleElement hb c : AdjoinRoot f) =
      AdjoinRoot.mk f (samplePolynomial g c) :=
  rfl

private theorem sampleElement_eq_basis_sum
    (hb : CheckedBasis f g)
    (b : Module.Basis (Fin r) F (fixedPowerSubalgebra F (AdjoinRoot f)))
    (hg : ∀ i, AdjoinRoot.mk f (g i) = (b i : AdjoinRoot f))
    (c : Fin r → F) :
    sampleElement hb c = ∑ i, c i • b i := by
  apply Subtype.ext
  exact mk_samplePolynomial_eq_basis_sum b hg c

/-- Every sampled coefficient is exactly the corresponding basis coordinate. -/
private theorem sampleElement_repr
    (hb : CheckedBasis f g)
    (b : Module.Basis (Fin r) F (fixedPowerSubalgebra F (AdjoinRoot f)))
    (hg : ∀ i, AdjoinRoot.mk f (g i) = (b i : AdjoinRoot f))
    (c : Fin r → F) (i : Fin r) :
    b.repr (sampleElement hb c) i = c i := by
  classical
  rw [sampleElement_eq_basis_sum hb b hg c]
  simp [Finsupp.single_apply]

private theorem sampleElement_equivFun
    (hb : CheckedBasis f g)
    (b : Module.Basis (Fin r) F (fixedPowerSubalgebra F (AdjoinRoot f)))
    (hg : ∀ i, AdjoinRoot.mk f (g i) = (b i : AdjoinRoot f))
    (c : Fin r → F) :
    b.equivFun (sampleElement hb c) = c := by
  ext i
  change b.repr (sampleElement hb c) i = c i
  exact sampleElement_repr hb b hg c i

theorem sampleElement_bijective (hb : CheckedBasis f g) :
    Function.Bijective (sampleElement hb) := by
  let b : Module.Basis (Fin r) F (fixedPowerSubalgebra F (AdjoinRoot f)) := Classical.choose hb
  have hg : ∀ i, AdjoinRoot.mk f (g i) = (b i : AdjoinRoot f) :=
    fun i => (Classical.choose_spec hb i).2
  have h : sampleElement hb = fun c => b.equivFun.symm c := by
    funext c
    apply b.equivFun.injective
    calc
      b.equivFun (sampleElement hb c) = c :=
        sampleElement_equivFun hb b hg c
      _ = b.equivFun (b.equivFun.symm c) :=
        (b.equivFun.apply_symm_apply c).symm
  rw [h]
  exact b.equivFun.symm.bijective

/-- This equivalence has the actual polynomial sampler as its forward map. -/
def sampleEquiv (hb : CheckedBasis f g) :
    (Fin r → F) ≃ (fixedPowerSubalgebra F (AdjoinRoot f)) :=
  Equiv.ofBijective (sampleElement hb) (sampleElement_bijective hb)

@[simp]
private theorem sampleEquiv_apply (hb : CheckedBasis f g) (c : Fin r → F) :
    sampleEquiv hb c = sampleElement hb c :=
  rfl

/-- The supplied basis gives a finite enumeration. -/
@[implicit_reducible] def fixedFintype (hb : CheckedBasis f g) : Fintype (fixedPowerSubalgebra F (AdjoinRoot f)) :=
  Fintype.ofEquiv (Fin r → F) (sampleEquiv hb)

end ConcreteBasis

/-! Elementary finite-PMF facts used below. -/

private theorem eq_uniform_of_constant
    {α : Type*} [Fintype α] [Nonempty α]
    (p : PMF α) (h : ∀ a b, p a = p b) :
    p = PMF.uniformOfFintype α := by
  ext a
  calc
    p a = (∑' b : α, PMF.uniformOfFintype α b) * p a := by
      rw [PMF.tsum_coe, one_mul]
    _ = ∑' b : α, PMF.uniformOfFintype α b * p a := by
      rw [ENNReal.tsum_mul_right]
    _ = ∑' b : α, PMF.uniformOfFintype α a * p b := by
      apply tsum_congr
      intro b
      simp only [PMF.uniformOfFintype_apply, h b a]
    _ = PMF.uniformOfFintype α a * ∑' b : α, p b := by
      rw [ENNReal.tsum_mul_left]
    _ = PMF.uniformOfFintype α a := by
      rw [PMF.tsum_coe, mul_one]

private theorem map_equiv_apply
    {α β : Type*} (p : PMF α) (e : α ≃ β) (b : β) :
    (p.map e) b = p (e.symm b) := by
  classical
  obtain ⟨a, rfl⟩ := e.surjective b
  simp [PMF.map_apply, e.injective.eq_iff]

private theorem map_uniform_equiv
    {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  apply eq_uniform_of_constant
  intro a b
  rw [map_equiv_apply, map_equiv_apply]
  simp only [PMF.uniformOfFintype_apply]

section SamplingLaws

variable {F : Type*} [Field F] [Fintype F]
variable {r : ℕ} {f : F[X]} {g : Fin r → F[X]}

/-- Exact uniformity for any chosen enumeration of the fixed algebra. -/
private theorem sample_uniform
    [Fintype (fixedPowerSubalgebra F (AdjoinRoot f))] (hb : CheckedBasis f g) :
    (PMF.uniformOfFintype (Fin r → F)).map (sampleElement hb) =
      PMF.uniformOfFintype (fixedPowerSubalgebra F (AdjoinRoot f)) := by
  exact map_uniform_equiv (sampleEquiv hb)

/-- The same statement requiring only `CheckedBasis`, which supplies finiteness. -/
theorem sample_uniform_of_checkedBasis (hb : CheckedBasis f g) :
    letI := fixedFintype hb
    (PMF.uniformOfFintype (Fin r → F)).map (sampleElement hb) =
      PMF.uniformOfFintype (fixedPowerSubalgebra F (AdjoinRoot f)) := by
  letI := fixedFintype hb
  exact sample_uniform hb

/-- Any equivalence with `F^r` sends the sampler output to a uniform vector. -/
theorem sample_coordinates_uniform
    (hb : CheckedBasis f g)
    (e : (fixedPowerSubalgebra F (AdjoinRoot f)) ≃ (Fin r → F)) :
    (PMF.uniformOfFintype (Fin r → F)).map
        (fun c => e (sampleElement hb c)) =
      PMF.uniformOfFintype (Fin r → F) := by
  exact map_uniform_equiv ((sampleEquiv hb).trans e)

end SamplingLaws

end

end ANTLocal.Ch20.Berlekamp.Sampling
end

@[expose] public section
open Polynomial ANTLocal.Computation
universe u

namespace ANTLocal.Ch20.Berlekamp

/-- Replacing the refined logarithmic factor-count bound by the crude bound
weakens the running-time bound. -/
theorem refined_b2_time_le_crude (C r n q : ℕ) :
    C * max 1 (Nat.size r) * n ^ 2 * max 1 (Nat.size q) ≤
      C * max 1 r * n ^ 2 * max 1 (Nat.size q) := by
  have hr : max 1 (Nat.size r) ≤ max 1 r :=
    max_le_max (le_refl 1) (Nat.size_le.mpr r.lt_two_pow_self)
  exact Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hr))

/-- A certified refined B2 bound yields the coarse bound for the same program. -/
theorem crude_b2_expected_cost_of_refined
    (admissible : ∀ (F : Type u) [Field F] [Fintype F] (r : ℕ)
      (_ : F[X]) (_ : Fin r → F[X]), Prop)
    (refined :
      ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
        ∀ (F : Type u) [Field F] [Fintype F] (r : ℕ) (f : F[X])
          (g : Fin r → F[X]),
          f.Monic → Squarefree f → 0 < f.natDegree → admissible F r f g →
            RandomFieldRAM.LasVegasWithin code
              (polynomialInput [Fintype.card F, r] (f :: List.ofFn g))
              (CompleteFactorization f)
              (C * max 1 (Nat.size r) * f.natDegree ^ 2 *
                max 1 (Nat.size (Fintype.card F)))
              (C * (f.natDegree + 1) ^ 2)) :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F] (r : ℕ) (f : F[X])
        (g : Fin r → F[X]),
        f.Monic → Squarefree f → 0 < f.natDegree → admissible F r f g →
          RandomFieldRAM.LasVegasWithin code
            (polynomialInput [Fintype.card F, r] (f :: List.ofFn g))
            (CompleteFactorization f)
            (C * max 1 r * f.natDegree ^ 2 *
              max 1 (Nat.size (Fintype.card F)))
            (C * (f.natDegree + 1) ^ 2) := by
  obtain ⟨code, C, hC, href⟩ := refined
  refine ⟨code, C, hC, ?_⟩
  intro F _ _ r f g mf sf df hb
  obtain ⟨done, output, cost, space⟩ := href F r f g mf sf df hb
  have h := refined_b2_time_le_crude C r f.natDegree (Fintype.card F)
  exact ⟨done, output, cost.trans (by exact_mod_cast h), space⟩

/-- The same transport for the counted semantics, including its one-field-
operation-per-random-draw accounting. -/
theorem crude_b2_expected_cost_counted_of_refined
    (admissible : ∀ (F : Type u) [Field F] [Fintype F] (r : ℕ)
      (_ : F[X]) (_ : Fin r → F[X]), Prop)
    (refined :
      ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
        ∀ (F : Type u) [Field F] [Fintype F] (r : ℕ) (f : F[X])
          (g : Fin r → F[X]),
          f.Monic → Squarefree f → 0 < f.natDegree → admissible F r f g →
            CountedRandomFieldRAM.LasVegasWithin code
              (polynomialInput [Fintype.card F, r] (f :: List.ofFn g))
              (CompleteFactorization f)
              (C * max 1 (Nat.size r) * f.natDegree ^ 2 *
                max 1 (Nat.size (Fintype.card F)))
              (C * (f.natDegree + 1) ^ 2)) :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F] (r : ℕ) (f : F[X])
        (g : Fin r → F[X]),
        f.Monic → Squarefree f → 0 < f.natDegree → admissible F r f g →
          CountedRandomFieldRAM.LasVegasWithin code
            (polynomialInput [Fintype.card F, r] (f :: List.ofFn g))
            (CompleteFactorization f)
            (C * max 1 r * f.natDegree ^ 2 *
              max 1 (Nat.size (Fintype.card F)))
            (C * (f.natDegree + 1) ^ 2) := by
  obtain ⟨code, C, hC, href⟩ := refined
  refine ⟨code, C, hC, ?_⟩
  intro F _ _ r f g mf sf df hb
  obtain ⟨⟨done, output, cost, space⟩, counted⟩ := href F r f g mf sf df hb
  have h := refined_b2_time_le_crude C r f.natDegree (Fintype.card F)
  exact ⟨⟨done, output, cost.trans (by exact_mod_cast h), space⟩,
    counted.trans (by exact_mod_cast h)⟩

end ANTLocal.Ch20.Berlekamp
end
