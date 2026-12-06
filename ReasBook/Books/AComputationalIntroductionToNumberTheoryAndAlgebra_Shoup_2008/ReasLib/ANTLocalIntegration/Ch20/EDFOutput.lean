/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_1_2
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.FieldDivision
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_5
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Proposition_20_5_2
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Data.Nat.Size
import Mathlib.Analysis.SpecificLimits.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.Basic
@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal

namespace ANTLocal.Ch20.Theorem_20_5_2




end ANTLocal.Ch20.Theorem_20_5_2

@[expose] public section

namespace ANTLocal.Ch20.EqualDegreeOutput
open ANTLocal.Computation Polynomial UniqueFactorizationMonoid

private theorem degree_of_blocks {F : Type*} [Field F] (k : ℕ) (l : List F[X])
    (hl : ∀ g ∈ l, g.Monic ∧ g.natDegree = k) :
    l.prod.Monic ∧ l.prod.natDegree = k*l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨ma, da⟩ := hl a (by simp)
    obtain ⟨mr, dr⟩ := ih (fun g hg => hl g (by simp [hg]))
    refine ⟨ma.mul mr, ?_⟩
    rw [List.prod_cons, natDegree_mul ma.ne_zero mr.ne_zero, da, dr, List.length_cons, Nat.mul_succ]
    omega

/-- For the equal-degree input of the splitting algorithm the terminal list
of irreducibles can be encoded with the original multiplicities and product.
Its exact length is controlled by the common degree. -/
theorem encoded_equal_degree_factors {F : Type*} [Field F] (f : F[X]) (k : ℕ)
    (hm : f.Monic) (hs : Squarefree f)
    (degree : ∀ g : F[X], Irreducible g → g ∣ f → g.natDegree = k) :
    ∃ (out : FieldRAM.Output F) (factors : List (F[X] × ℕ)),
      factorizationOutput out factors ∧
      (∀ z ∈ factors, z.1.Monic ∧ Irreducible z.1 ∧ z.1.natDegree=k ∧ z.2=1) ∧
      factors.Pairwise (fun a b => a.1 ≠ b.1) ∧ (factors.map Prod.fst).prod=f ∧
      k*factors.length=f.natDegree := by
  classical
  let l := (normalizedFactors f).toList
  have each (g : F[X]) (mem : g ∈ l) : g.Monic ∧ Irreducible g ∧ g.natDegree=k := by
    obtain ⟨i,m,div⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp (Multiset.mem_toList.mp mem)
    exact ⟨m,i,degree g i div⟩
  have nodup : l.Nodup := by
    apply Multiset.coe_nodup.mp
    simpa only [l, Multiset.coe_toList] using
      (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  have product : l.prod = f := by
    rw [show l.prod = (normalizedFactors f).prod from Multiset.prod_toList _]
    simpa [hm.leadingCoeff] using Polynomial.leadingCoeff_mul_prod_normalizedFactors f
  let pairs := l.map fun g => (g, (1 : ℕ))
  let out : FieldRAM.Output F := ⟨(pairs.map (fun z => [z.1.natDegree+1,z.2])).flatten,
      (pairs.map (fun z => polynomialCoefficients z.1)).flatten⟩
  refine ⟨out,pairs,⟨rfl,rfl⟩,?_,?_,?_,?_⟩
  · intro z mem
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
    exact ⟨(each g hg).1, (each g hg).2.1, (each g hg).2.2, rfl⟩
  · exact List.pairwise_map.mpr nodup
  · simpa [pairs,List.map_map,Function.comp_def] using product
  · have eq := (degree_of_blocks k l (fun g hg => ⟨(each g hg).1,(each g hg).2.2⟩)).2
    simpa [pairs,product] using eq.symm

end ANTLocal.Ch20.EqualDegreeOutput

namespace ANTLocal.Ch20.EqualDegreeOutput
open Polynomial ANTLocal.Computation FieldRAM

/-- Field coefficients already occupy their final addresses in a leaf of the
equal-degree recursion. Only the two output lengths and multiplicity change. -/
def leafProgram : Program :=
  [.natConst 4 0, .natAdd 1 2 4, .natConst 0 2, .natConst 3 1, .halt]

theorem leaf_program_executes {F : Type*} [Field F] (p : F[X]) (k q : ℕ) :
    Executes leafProgram (polynomialInput [k,q] [p])
      ⟨[p.natDegree+1,1], polynomialCoefficients p⟩ 5 0 (p.natDegree+1) := by
  classical
  let xs := polynomialCoefficients p
  have len : xs.length=p.natDegree+1 := by simp [xs,polynomialCoefficients]
  let inp : Input F := ⟨[k,q,p.natDegree+1],xs⟩
  have inputs : polynomialInput [k,q] [p]=inp := by simp [polynomialInput,inp,xs]
  rw [inputs]
  unfold Executes
  simp [run,step,leafProgram,initial,inp,nextNat,readOutput,len,List.ofFn_succ,Function.update,xs,polynomialCoefficients]

/-- When the residual polynomial has the common irreducible degree, the
recursion terminates with a single irreducible. The returned dense encoding
takes zero field operations and exactly one coefficient buffer. -/
theorem equal_degree_leaf {F : Type*} [Field F] (f : F[X]) (k q : ℕ)
    (hm : f.Monic) (hs : Squarefree f) (hk : 0<k) (deg : f.natDegree=k)
    (each : ∀ g : F[X], Irreducible g → g ∣ f → g.natDegree=k) :
    Irreducible f ∧
      ∃ out : Output F, factorizationOutput out [(f,1)] ∧
        Executes leafProgram (polynomialInput [k,q] [f]) out 5 0 (k+1) := by
  obtain ⟨_,l,_,good,_,prod,size⟩ := encoded_equal_degree_factors f k hm hs each
  have one : l.length=1 := by exact Nat.eq_of_mul_eq_mul_left hk (by simpa [deg] using size : k*l.length=k*1)
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp one
  have irr := (good z (by simp)).2.1
  simp at prod
  refine ⟨prod ▸ irr,⟨[f.natDegree+1,1], polynomialCoefficients f⟩,?_,?_⟩
  · simp [factorizationOutput]
  · simpa only [←deg] using leaf_program_executes f k q

end ANTLocal.Ch20.EqualDegreeOutput

end

@[expose] public section
open scoped BigOperators ENNReal

namespace ANTLocal.Ch20.EqualDegreeOutput

/-- The probability of an event on a finite weighted source.
Normalization of the weights is imposed separately when needed. -/
noncomputable def sourceProbability {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ≥0∞) (A : Ω → Prop) : ℝ≥0∞ := by
  classical
  exact ∑ ω, if A ω then w ω else 0

/-- The expected number of rounds of a natural-valued random variable on a
finite weighted source. This is a weighted mean, not an abstract cost model. -/
noncomputable def sourceExpectedRounds {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ≥0∞) (rounds : Ω → ℕ) : ℝ≥0∞ :=
  ∑ ω, w ω * (rounds ω : ℝ≥0∞)

/-- Inclusion of events increases their probability. -/
theorem sourceProbability_mono {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ≥0∞) {A B : Ω → Prop}
    (h : ∀ ω, A ω → B ω) :
    sourceProbability w A ≤ sourceProbability w B := by
  classical
  unfold sourceProbability
  apply Finset.sum_le_sum
  intro ω _
  by_cases hA : A ω
  · simp [hA, h ω hA]
  · simp [hA]

/-- An event has probability at most one on a normalized finite source. -/
theorem sourceProbability_le_one {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ≥0∞) (hw : ∑ ω, w ω = 1) (A : Ω → Prop) :
    sourceProbability w A ≤ 1 := by
  classical
  calc
    sourceProbability w A ≤ ∑ ω, w ω := by
      unfold sourceProbability
      apply Finset.sum_le_sum
      intro ω _
      split_ifs <;> simp
    _ = 1 := hw

/-- The union bound for a finitely indexed cover of an event. Neither
independence nor disjointness is required. -/
theorem sourceProbability_le_sum_of_cover
    {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ≥0∞) (A : Ω → Prop) (B : ι → Ω → Prop)
    (hcover : ∀ ω, A ω → ∃ i, B i ω) :
    sourceProbability w A ≤ ∑ i, sourceProbability w (B i) := by
  classical
  unfold sourceProbability
  calc
    (∑ ω, if A ω then w ω else 0) ≤
        ∑ ω, ∑ i, if B i ω then w ω else 0 := by
      apply Finset.sum_le_sum
      intro ω _
      by_cases hA : A ω
      · obtain ⟨i, hi⟩ := hcover ω hA
        simp only [if_pos hA]
        calc
          w ω = (if B i ω then w ω else 0) := by simp [hi]
          _ ≤ ∑ j, if B j ω then w ω else 0 :=
            Finset.single_le_sum (f := fun j : ι => if B j ω then w ω else 0)
              (fun _ _ => zero_le) (Finset.mem_univ i)
      · simp only [if_neg hA]
        exact zero_le
    _ = ∑ i, ∑ ω, if B i ω then w ω else 0 := by
      rw [Finset.sum_comm]

private theorem tsum_indicator_lt (n : ℕ) (a : ℝ≥0∞) :
    (∑' t : ℕ, if t < n then a else 0) = a * (n : ℝ≥0∞) := by
  classical
  calc
    (∑' t : ℕ, if t < n then a else 0) =
        ∑ t ∈ Finset.range n, if t < n then a else 0 := by
      apply tsum_eq_sum
      intro t ht
      have htn : ¬t < n := by
        simpa only [Finset.mem_range] using ht
      simp [htn]
    _ = ∑ _t ∈ Finset.range n, a := by
      apply Finset.sum_congr rfl
      intro t ht
      simp [Finset.mem_range.mp ht]
    _ = a * (n : ℝ≥0∞) := by
      simp [nsmul_eq_mul, mul_comm]

/-- The tail-sum identity for an actual natural-valued random variable on a
finite source. The tail at time `t` is the event that round `t + 1` is needed. -/
theorem sourceExpectedRounds_eq_tsum_tail
    {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ≥0∞) (rounds : Ω → ℕ) :
    sourceExpectedRounds w rounds =
      ∑' t : ℕ, sourceProbability w (fun ω => t < rounds ω) := by
  classical
  calc
    sourceExpectedRounds w rounds =
        ∑' ω, w ω * (rounds ω : ℝ≥0∞) := by
      unfold sourceExpectedRounds
      exact (tsum_fintype
        (fun ω => w ω * (rounds ω : ℝ≥0∞))).symm
    _ = ∑' ω, ∑' t : ℕ, if t < rounds ω then w ω else 0 := by
      apply tsum_congr
      intro ω
      exact (tsum_indicator_lt (rounds ω) (w ω)).symm
    _ = ∑' t : ℕ, ∑' ω, if t < rounds ω then w ω else 0 := by
      rw [ENNReal.tsum_comm]
    _ = ∑' t : ℕ,
        sourceProbability w (fun ω => t < rounds ω) := by
      apply tsum_congr
      intro t
      simp only [sourceProbability, tsum_fintype]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h : t < rounds ω <;> simp [h]

/-- If every surviving splitting process has a surviving distinct pair,
and every such pair survives `t` rounds with probability at most `2⁻ᵗ`,
then the whole process has tail at most `min 1 (r² * 2⁻ᵗ)`.

Only the finite index type `Fin r × Fin r` is used for the union bound.
The statement also applies when `r = 0` or `r = 1`. -/
theorem whole_survival_le_of_pair_survival
    {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ≥0∞) (hw : ∑ ω, w ω = 1)
    (r : ℕ) (rounds : Ω → ℕ)
    (pairSurvives : Fin r → Fin r → ℕ → Ω → Prop)
    (hcover : ∀ t ω, t < rounds ω →
      ∃ i j : Fin r, i < j ∧ pairSurvives i j t ω)
    (hpair : ∀ i j : Fin r, i < j → ∀ t : ℕ,
      sourceProbability w (pairSurvives i j t) ≤
        (1 / 2 : ℝ≥0∞) ^ t)
    (t : ℕ) :
    sourceProbability w (fun ω => t < rounds ω) ≤
      min 1 ((r : ℝ≥0∞) ^ 2 * (1 / 2 : ℝ≥0∞) ^ t) := by
  classical
  have hUnion :
      sourceProbability w (fun ω => t < rounds ω) ≤
        ∑ ij : Fin r × Fin r,
          sourceProbability w
            (fun ω => ij.1 < ij.2 ∧
              pairSurvives ij.1 ij.2 t ω) := by
    apply sourceProbability_le_sum_of_cover
    intro ω hω
    obtain ⟨i, j, hij, hp⟩ := hcover t ω hω
    exact ⟨(i, j), hij, hp⟩
  have hbound :
      sourceProbability w (fun ω => t < rounds ω) ≤
        (r : ℝ≥0∞) ^ 2 * (1 / 2 : ℝ≥0∞) ^ t := by
    calc
      sourceProbability w (fun ω => t < rounds ω) ≤
          ∑ ij : Fin r × Fin r,
            sourceProbability w
              (fun ω => ij.1 < ij.2 ∧
                pairSurvives ij.1 ij.2 t ω) := hUnion
      _ ≤ ∑ _ij : Fin r × Fin r, (1 / 2 : ℝ≥0∞) ^ t := by
        apply Finset.sum_le_sum
        intro ij _
        by_cases hij : ij.1 < ij.2
        · calc
            _ ≤ sourceProbability w
                (pairSurvives ij.1 ij.2 t) :=
              sourceProbability_mono w (fun _ h => h.2)
            _ ≤ _ := hpair ij.1 ij.2 hij t
        · simp [sourceProbability, hij]
      _ = (r : ℝ≥0∞) ^ 2 * (1 / 2 : ℝ≥0∞) ^ t := by
        simp [nsmul_eq_mul, pow_two, Nat.cast_mul]
  exact le_min (sourceProbability_le_one w hw _) hbound

/-- The geometric series used for the residual tail, evaluated in `ENNReal`. -/
theorem half_geometric_tsum :
    (∑' t : ℕ, (1 / 2 : ℝ≥0∞) ^ t) = 2 := by
  rw [ENNReal.tsum_geometric] <;> norm_num

private theorem scaled_half_after_cutoff
    (r k t : ℕ) (hr : r ≤ 2 ^ k) :
    (r : ℝ≥0∞) ^ 2 * (1 / 2 : ℝ≥0∞) ^ (t + 2 * k) ≤
      (1 / 2 : ℝ≥0∞) ^ t := by
  have hr' : (r : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ k := by
    exact_mod_cast hr
  have hsq : (r : ℝ≥0∞) ^ 2 ≤ (2 : ℝ≥0∞) ^ (2 * k) := by
    calc
      (r : ℝ≥0∞) ^ 2 = (r : ℝ≥0∞) * (r : ℝ≥0∞) := by
        rw [pow_two]
      _ ≤ (2 : ℝ≥0∞) ^ k * (2 : ℝ≥0∞) ^ k :=
        mul_le_mul' hr' hr'
      _ = (2 : ℝ≥0∞) ^ (2 * k) := by
        rw [← pow_add, two_mul]
  calc
    (r : ℝ≥0∞) ^ 2 * (1 / 2 : ℝ≥0∞) ^ (t + 2 * k) =
        ((r : ℝ≥0∞) ^ 2 * (1 / 2 : ℝ≥0∞) ^ (2 * k)) *
          (1 / 2 : ℝ≥0∞) ^ t := by
      rw [Nat.add_comm t (2 * k), pow_add, ← mul_assoc]
    _ ≤ ((2 : ℝ≥0∞) ^ (2 * k) *
          (1 / 2 : ℝ≥0∞) ^ (2 * k)) *
          (1 / 2 : ℝ≥0∞) ^ t :=
      mul_le_mul_left (mul_le_mul_left hsq _) _
    _ = (1 / 2 : ℝ≥0∞) ^ t := by
      rw [← mul_pow]
      simp [one_div, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)]

private theorem split_tail_sum (f : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑' t : ℕ, f t) = (∑ i ∈ Finset.range k, f i)+(∑' t : ℕ, f (t+k)) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
      rw [tsum_eq_zero_add' ENNReal.summable, ih, Finset.sum_range_succ']
      simp [add_assoc, add_comm, add_left_comm]

/-- Split the capped geometric series after `2 * k` terms. If `r ≤ 2^k`,
the shifted residual series is bounded termwise by the half-geometric
series, whose sum is two. -/
theorem capped_geometric_tsum_le_of_le_pow
    (r k : ℕ) (hr : r ≤ 2 ^ k) :
    (∑' t : ℕ,
      min 1 ((r : ℝ≥0∞) ^ 2 * (1 / 2 : ℝ≥0∞) ^ t)) ≤
      ((2 * k + 2 : ℕ) : ℝ≥0∞) := by
  let f : ℕ → ℝ≥0∞ :=
    fun t => min 1 ((r : ℝ≥0∞) ^ 2 * (1 / 2 : ℝ≥0∞) ^ t)
  have hsplit :
      (∑' t : ℕ, f t) =
        (∑ t ∈ Finset.range (2 * k), f t) +
          ∑' t : ℕ, f (t + 2 * k) := by
    exact split_tail_sum f (2*k)
  change (∑' t : ℕ, f t) ≤ _
  rw [hsplit]
  calc
    (∑ t ∈ Finset.range (2 * k), f t) +
        (∑' t : ℕ, f (t + 2 * k)) ≤
      (∑ _t ∈ Finset.range (2 * k), (1 : ℝ≥0∞)) +
        ∑' t : ℕ, (1 / 2 : ℝ≥0∞) ^ t := by
      apply add_le_add
      · apply Finset.sum_le_sum
        intro t _
        exact min_le_left _ _
      · apply ENNReal.tsum_le_tsum
        intro t
        exact (min_le_right _ _).trans
          (scaled_half_after_cutoff r k t hr)
    _ = ((2 * k + 2 : ℕ) : ℝ≥0∞) := by
      rw [half_geometric_tsum]
      simp [nsmul_eq_mul]

/-- The capped pair-survival tail has total mass at most
`2 * Nat.size r + 2`. There is no positivity assumption on `r`. -/
theorem capped_geometric_tsum_le (r : ℕ) :
    (∑' t : ℕ,
      min 1 ((r : ℝ≥0∞) ^ 2 * (1 / 2 : ℝ≥0∞) ^ t)) ≤
      ((2 * Nat.size r + 2 : ℕ) : ℝ≥0∞) := by
  apply capped_geometric_tsum_le_of_le_pow r (Nat.size r)
  exact (Nat.lt_size_self r).le

/-- With zero factors, the capped pair-survival series is exactly zero. -/
@[simp] theorem capped_geometric_tsum_zero :
    (∑' t : ℕ,
      min (1 : ℝ≥0∞) ((0 : ℝ≥0∞) ^ 2 *
        (1 / 2 : ℝ≥0∞) ^ t)) = 0 := by
  simp

/-- A direct whole-tail hypothesis suffices for the expected-round bound.
No pair events or normalization hypothesis are needed in this version. -/
theorem expected_rounds_le_of_tail
    {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ≥0∞) (rounds : Ω → ℕ) (r : ℕ)
    (htail : ∀ t : ℕ,
      sourceProbability w (fun ω => t < rounds ω) ≤
        min 1 ((r : ℝ≥0∞) ^ 2 * (1 / 2 : ℝ≥0∞) ^ t)) :
    sourceExpectedRounds w rounds ≤
      ((2 * Nat.size r + 2 : ℕ) : ℝ≥0∞) := by
  calc
    sourceExpectedRounds w rounds =
        ∑' t : ℕ, sourceProbability w (fun ω => t < rounds ω) :=
      sourceExpectedRounds_eq_tsum_tail w rounds
    _ ≤ ∑' t : ℕ,
        min 1 ((r : ℝ≥0∞) ^ 2 * (1 / 2 : ℝ≥0∞) ^ t) :=
      ENNReal.tsum_le_tsum htail
    _ ≤ ((2 * Nat.size r + 2 : ℕ) : ℝ≥0∞) :=
      capped_geometric_tsum_le r

/-- Pair-survival estimates imply the logarithmic expected-round bound
for a splitting process on a normalized finite probability source. -/
theorem expected_rounds_le_of_pair_survival
    {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ≥0∞) (hw : ∑ ω, w ω = 1)
    (r : ℕ) (rounds : Ω → ℕ)
    (pairSurvives : Fin r → Fin r → ℕ → Ω → Prop)
    (hcover : ∀ t ω, t < rounds ω →
      ∃ i j : Fin r, i < j ∧ pairSurvives i j t ω)
    (hpair : ∀ i j : Fin r, i < j → ∀ t : ℕ,
      sourceProbability w (pairSurvives i j t) ≤
        (1 / 2 : ℝ≥0∞) ^ t) :
    sourceExpectedRounds w rounds ≤
      ((2 * Nat.size r + 2 : ℕ) : ℝ≥0∞) := by
  apply expected_rounds_le_of_tail w rounds r
  intro t
  exact whole_survival_le_of_pair_survival
    w hw r rounds pairSurvives hcover hpair t

/-- For zero factors, the surviving-pair cover forces every outcome to
require zero rounds. In particular, the expectation is exactly zero,
without any assumption on the weights. -/
theorem expected_rounds_zero_factors
    {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ≥0∞) (rounds : Ω → ℕ)
    (pairSurvives : Fin 0 → Fin 0 → ℕ → Ω → Prop)
    (hcover : ∀ t ω, t < rounds ω →
      ∃ i j : Fin 0, i < j ∧ pairSurvives i j t ω) :
    sourceExpectedRounds w rounds = 0 := by
  have hrounds : ∀ ω, rounds ω = 0 := by
    intro ω
    by_contra h
    obtain ⟨i, j, hij, hp⟩ :=
      hcover 0 ω (Nat.pos_of_ne_zero h)
    exact Fin.elim0 i
  simp [sourceExpectedRounds, hrounds]

end ANTLocal.Ch20.EqualDegreeOutput
end

@[expose] public section
namespace ANTLocal.Ch20.EqualDegreeOutput

open Polynomial
open scoped Classical

private theorem binaryTracePolynomial_one_succ
    {E : Type*} [Field E] (n : ℕ) :
    binaryTracePolynomial (F := E) (n + 1) 1 =
      binaryTracePolynomial (F := E) n 1 + X ^ (2 ^ n) := by
  simp only [binaryTracePolynomial, Nat.mul_one, Finset.sum_range_succ]

private theorem binaryTracePolynomial_eval_one_succ
    {E : Type*} [Field E] (n : ℕ) (x : E) :
    (binaryTracePolynomial (F := E) (n + 1) 1).eval x =
      (binaryTracePolynomial (F := E) n 1).eval x + x ^ (2 ^ n) := by
  rw [binaryTracePolynomial_one_succ]
  simp

private theorem charTwo_add_self
    {E : Type*} [Field E] [CharP E 2] (x : E) :
    x + x = 0 := by
  have htwo : (2 : E) = 0 := CharP.cast_eq_zero E 2
  rw [← two_mul, htwo, zero_mul]

private theorem charTwo_square_add
    {E : Type*} [Field E] [CharP E 2] (x y : E) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have htwo : (2 : E) = 0 := CharP.cast_eq_zero E 2
  simp [add_sq, htwo]

private theorem charTwo_pow_two_pow_add
    {E : Type*} [Field E] [CharP E 2] (n : ℕ) (x y : E) :
    (x + y) ^ (2 ^ n) = x ^ (2 ^ n) + y ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (x + y) ^ (2 ^ (n + 1)) =
            ((x + y) ^ (2 ^ n)) ^ 2 := by
          rw [pow_succ, pow_mul]
        _ = (x ^ (2 ^ n) + y ^ (2 ^ n)) ^ 2 := by rw [ih]
        _ = (x ^ (2 ^ n)) ^ 2 + (y ^ (2 ^ n)) ^ 2 :=
          charTwo_square_add _ _
        _ = x ^ (2 ^ (n + 1)) + y ^ (2 ^ (n + 1)) := by
          congr 1 <;> rw [← pow_mul, pow_succ]

theorem binaryTracePolynomial_eval_add
    {E : Type*} [Field E] [CharP E 2] (n : ℕ) (x y : E) :
    (binaryTracePolynomial (F := E) n 1).eval (x + y) =
      (binaryTracePolynomial (F := E) n 1).eval x +
        (binaryTracePolynomial (F := E) n 1).eval y := by
  induction n with
  | zero => simp [binaryTracePolynomial]
  | succ n ih =>
      simp only [binaryTracePolynomial_eval_one_succ, ih,
        charTwo_pow_two_pow_add]
      ring

theorem binaryTracePolynomial_eval_frobenius
    {E : Type*} [Field E] [CharP E 2] (n : ℕ) (x : E) :
    ((binaryTracePolynomial (F := E) n 1).eval x) ^ 2 +
        (binaryTracePolynomial (F := E) n 1).eval x =
      x ^ (2 ^ n) + x := by
  have htwo : (2 : E) = 0 := CharP.cast_eq_zero E 2
  induction n with
  | zero =>
      simpa [binaryTracePolynomial] using (charTwo_add_self x).symm
  | succ n ih =>
      have hp : (x ^ (2 ^ n)) ^ 2 = x ^ (2 ^ (n + 1)) := by
        rw [← pow_mul, pow_succ]
      simp only [binaryTracePolynomial_eval_one_succ,
        charTwo_square_add, hp]
      linear_combination ih + x ^ (2 ^ n) * htwo

theorem binaryTracePolynomial_eval_zero_or_one
    {E : Type*} [Field E] [Fintype E] [CharP E 2]
    (m : ℕ) (hcard : Fintype.card E = 2 ^ m) (x : E) :
    (binaryTracePolynomial (F := E) m 1).eval x = 0 ∨
      (binaryTracePolynomial (F := E) m 1).eval x = 1 := by
  let t : E := (binaryTracePolynomial (F := E) m 1).eval x
  change t = 0 ∨ t = 1
  have hs : t ^ 2 + t = 0 := by
    have h := binaryTracePolynomial_eval_frobenius (E := E) m x
    rw [← hcard, FiniteField.pow_card, charTwo_add_self] at h
    exact h
  have htwo : (2 : E) = 0 := CharP.cast_eq_zero E 2
  have hz : t * (t - 1) = 0 := by
    linear_combination hs - t * htwo
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

private theorem binaryTracePolynomial_one_natDegree_lt
    {E : Type*} [Field E] (n : ℕ) :
    (binaryTracePolynomial (F := E) n 1).natDegree < 2 ^ n := by
  induction n with
  | zero => simp [binaryTracePolynomial]
  | succ n ih =>
      rw [binaryTracePolynomial_one_succ]
      calc
        (binaryTracePolynomial (F := E) n 1 + X ^ (2 ^ n)).natDegree ≤
            max (binaryTracePolynomial (F := E) n 1).natDegree
              ((X : E[X]) ^ (2 ^ n)).natDegree :=
          Polynomial.natDegree_add_le _ _
        _ ≤ 2 ^ n := max_le (Nat.le_of_lt ih) (by simp)
        _ < 2 ^ (n + 1) := by
          rw [pow_succ]
          have hpos : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
          omega

theorem binaryTracePolynomial_one_ne_zero
    {E : Type*} [Field E] {m : ℕ} (hm : 0 < m) :
    binaryTracePolynomial (F := E) m 1 ≠ 0 := by
  cases m with
  | zero => omega
  | succ n =>
      have hc :
          (binaryTracePolynomial (F := E) n 1).coeff (2 ^ n) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (binaryTracePolynomial_one_natDegree_lt (E := E) n)
      have hc' :
          (binaryTracePolynomial (F := E) (n + 1) 1).coeff (2 ^ n) = 1 := by
        rw [binaryTracePolynomial_one_succ, Polynomial.coeff_add, hc]
        simp
      intro hz
      have heq := congrArg (fun q : E[X] => q.coeff (2 ^ n)) hz
      exact (one_ne_zero : (1 : E) ≠ 0)
        (by simpa only [hc', Polynomial.coeff_zero] using heq)

theorem exists_binaryTracePolynomial_eval_one
    {E : Type*} [Field E] [Fintype E] [CharP E 2]
    {m : ℕ} (hm : 0 < m) (hcard : Fintype.card E = 2 ^ m) :
    ∃ c : E, (binaryTracePolynomial (F := E) m 1).eval c = 1 := by
  classical
  let p : E[X] := binaryTracePolynomial (F := E) m 1
  have hp : p ≠ 0 := binaryTracePolynomial_one_ne_zero (E := E) hm
  have hne : ∃ c : E, p.eval c ≠ 0 := by
    by_contra hn
    push_neg at hn
    have hsub : (Finset.univ : Finset E) ⊆ p.roots.toFinset := by
      intro a _
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hn a))
    have hb : Fintype.card E ≤ p.natDegree := by
      calc
        Fintype.card E = (Finset.univ : Finset E).card := by simp
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := Polynomial.card_roots' p
    rw [hcard] at hb
    exact (not_le_of_gt
      (binaryTracePolynomial_one_natDegree_lt (E := E) m)) hb
  obtain ⟨c, hc⟩ := hne
  exact ⟨c,
    (binaryTracePolynomial_eval_zero_or_one (E := E) m hcard c).resolve_left hc⟩

theorem binaryTracePolynomial_eval_balanced
    {E : Type*} [Field E] [Fintype E] [CharP E 2]
    {m : ℕ} (hm : 0 < m) (hcard : Fintype.card E = 2 ^ m) :
    (Finset.univ.filter (fun x : E =>
      (binaryTracePolynomial (F := E) m 1).eval x = 0)).card = 2 ^ (m - 1) ∧
    (Finset.univ.filter (fun x : E =>
      (binaryTracePolynomial (F := E) m 1).eval x = 1)).card = 2 ^ (m - 1) := by
  classical
  let t : E → E := fun x => (binaryTracePolynomial (F := E) m 1).eval x
  change
    (Finset.univ.filter (fun x : E => t x = 0)).card = 2 ^ (m - 1) ∧
    (Finset.univ.filter (fun x : E => t x = 1)).card = 2 ^ (m - 1)
  have htadd (x y : E) : t (x + y) = t x + t y :=
    binaryTracePolynomial_eval_add (E := E) m x y
  have hvalues (x : E) : t x = 0 ∨ t x = 1 :=
    binaryTracePolynomial_eval_zero_or_one (E := E) m hcard x
  obtain ⟨c, hc⟩ := exists_binaryTracePolynomial_eval_one (E := E) hm hcard
  change t c = 1 at hc
  have heq :
      (Finset.univ.filter (fun x : E => t x = 0)).card =
        (Finset.univ.filter (fun x : E => t x = 1)).card := by
    refine Finset.card_bij (fun x _ => x + c) ?_ ?_ ?_
    · intro x hx
      have hx0 : t x = 0 := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [htadd, hx0, hc, zero_add]
    · intro x hx y hy h
      exact add_right_cancel h
    · intro y hy
      have hy1 : t y = 1 := (Finset.mem_filter.mp hy).2
      refine ⟨y + c, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [htadd, hy1, hc]
        exact charTwo_add_self (1 : E)
      · rw [add_assoc, charTwo_add_self, add_zero]
  have hsum :
      (Finset.univ.filter (fun x : E => t x = 0)).card +
        (Finset.univ.filter (fun x : E => t x = 1)).card =
      Fintype.card E := by
    calc
      _ = ∑ x : E, ((if t x = 0 then 1 else 0) +
          (if t x = 1 then 1 else 0) : ℕ) := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter,
          Finset.sum_add_distrib]
      _ = ∑ _x : E, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x _
        rcases hvalues x with h | h <;> simp [h]
      _ = Fintype.card E := by simp
  have hstep : m = (m - 1) + 1 := by omega
  have hpow : (2 : ℕ) ^ m = 2 * 2 ^ (m - 1) := by
    calc
      (2 : ℕ) ^ m = 2 ^ ((m - 1) + 1) :=
        congrArg (fun k : ℕ => (2 : ℕ) ^ k) hstep
      _ = 2 * 2 ^ (m - 1) := by rw [pow_succ, Nat.mul_comm]
  rw [hcard, hpow] at hsum
  constructor <;> omega

end ANTLocal.Ch20.EqualDegreeOutput
end

@[expose] public section
namespace ANTLocal.Ch20.EqualDegreeOutput
open Polynomial ANTLocal.Ch20
open scoped Classical

variable {F : Type*} [Field F]

noncomputable def children [DecidableEq F] (v h : F[X]) : Finset F[X] :=
  let d := monicGCD v h
  if d=1 ∨ d=h then {h} else {d,h/d}

private theorem monic_cut [DecidableEq F] (v h : F[X]) (hm : h.Monic) :
    let d := monicGCD v h
    d.Monic ∧ d ∣ h ∧ (h / d).Monic ∧ d * (h/d)=h := by
  let p := EuclideanDomain.gcd v h
  have pd : p ∣ h := EuclideanDomain.gcd_dvd_right _ _
  have pn : p ≠ 0 := fun hz => hm.ne_zero (zero_dvd_iff.mp (hz ▸ pd))
  let d := monicGCD v h
  have ed : d = normalize p := by
    change p * C p.leadingCoeff⁻¹ = normalize p
    rw [normalize_apply,Polynomial.coe_normUnit_of_ne_zero pn]
  have dd : d ∣ h := ed ▸ normalize_dvd_iff.mpr pd
  have dn : d ≠ 0 := fun hz => hm.ne_zero (zero_dvd_iff.mp (hz ▸ dd))
  have dm : d.Monic := (normalize_eq_self_iff_monic dn).mp (ed ▸ normalize_idem p)
  have div : h /ₘ d = h / d := divByMonic_eq_div _ dm
  have product : d * (h / d) = h := by
    simpa only [(modByMonic_eq_zero_iff_dvd dm).mpr dd,zero_add,div] using modByMonic_add_div h d
  refine ⟨dm,dd,?_,product⟩
  rw [← div]
  exact leadingCoeff_divByMonic_of_monic dm (degree_le_of_dvd dd hm.ne_zero) |>.trans hm

private theorem children_spec [DecidableEq F] (v h : F[X]) (hm : h.Monic)
    (hs : Squarefree h) (hp : 0<h.natDegree) :
    let s := children v h
    (∏ x ∈ s,x) = h ∧ 1 ≤ s.card ∧
      (∀ x ∈ s, x.Monic ∧ Squarefree x ∧ 0<x.natDegree ∧ x∣h) ∧
      (∀ x ∈ s, ∀ y ∈ s, x≠y → IsCoprime x y) := by
  obtain ⟨dm,dd,rm,prod⟩ := monic_cut v h hm
  let d := monicGCD v h
  let r := h/d
  change d.Monic at dm
  change d*r=h at prod
  have sf : Squarefree (d*r) := prod.symm ▸ hs
  by_cases keep : d=1 ∨ d=h
  · simp [children,d,keep,hm,hs,hp]
  · have d1 : d≠1 := fun e=>keep (.inl e)
    have r1 : r≠1 := by
      intro e
      apply keep
      right
      simpa only [e,mul_one] using prod
    have hne : d≠r := fun e => d1 (dm.eq_one_of_isUnit
      (IsRelPrime.of_squarefree_mul sf dvd_rfl (e ▸ dvd_rfl)))
    have rc : IsCoprime d r := by
      -- In a polynomial Euclidean domain relative primality is equivalent to a unit gcd.
      rw [← EuclideanDomain.gcd_isUnit_iff]
      exact IsRelPrime.of_squarefree_mul sf (EuclideanDomain.gcd_dvd_left _ _)
        (EuclideanDomain.gcd_dvd_right _ _)
    have dp : 0<d.natDegree := by
      by_contra hh
      exact d1 (eq_one_of_monic_natDegree_zero dm (by omega))
    have rp : 0<r.natDegree := by
      by_contra hh
      exact r1 (eq_one_of_monic_natDegree_zero rm (by omega))
    have rd : r∣h := prod ▸ dvd_mul_left r d
    change (∏ x ∈ children v h,x) = h ∧ _
    have ch : children v h = {d,r} := by simp [children,d,r,keep]
    rw [ch]
    refine ⟨by simpa [hne] using prod, by simp [hne],?_,?_⟩
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨dm,sf.of_mul_left,dp,dd⟩
      · exact ⟨rm,sf.of_mul_right,rp,rd⟩
    · intro x hx y hy xy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · contradiction
      · exact rc
      · exact rc.symm
      · contradiction

/-- Each monic squarefree parent is kept or split by a monic GCD and its quotient.
Disjoint children of different parents retain the original product and unique ancestry. -/
theorem split_partition (test : F[X] → F[X]) (f : F[X]) (H : Finset F[X])
    (prod : (∏ h ∈ H,h)=f)
    (good : ∀ h ∈ H, h.Monic ∧ Squarefree h ∧ 0<h.natDegree)
    (cop : ∀ a∈H, ∀ b∈H, a≠b → IsCoprime a b) :
    let K := H.biUnion (fun h => children (test h) h)
    (∏ h ∈ K,h)=f ∧ H.card ≤ K.card ∧
      (∀ h∈K, h.Monic ∧ Squarefree h ∧ 0<h.natDegree) ∧
      (∀ a∈K, ∀ b∈K, a≠b → IsCoprime a b) ∧
      (∀ h∈K, ∃! p, p∈H ∧ h∣p) := by
  classical
  let C := fun p => children (test p) p
  have hc (p : F[X]) (pH : p∈H) := children_spec (test p) p
    (good p pH).1 (good p pH).2.1 (good p pH).2.2
  have separate : Set.PairwiseDisjoint (↑H : Set F[X]) C := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro z za zb
    obtain ⟨zm,_,zp,da⟩ := (hc a ha).2.2.1 z za
    have db := ((hc b hb).2.2.1 z zb).2.2.2
    exact (not_isUnit_of_natDegree_pos z zp) ((cop a ha b hb ne).isUnit_of_dvd' da db)
  change (∏ h ∈ H.biUnion C,h)=f ∧ H.card ≤ (H.biUnion C).card ∧ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Finset.prod_biUnion separate,← prod]
    exact Finset.prod_congr rfl (fun p hp => (hc p hp).1)
  · rw [Finset.card_biUnion separate]
    calc
      H.card = ∑ _p∈H, 1 := by simp
      _ ≤ ∑ p∈H,(C p).card := Finset.sum_le_sum fun p hp => (hc p hp).2.1
  · intro z hz
    obtain ⟨p,hp,b⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨a,b,c,_⟩ := (hc p hp).2.2.1 z b
    exact ⟨a,b,c⟩
  · intro a ha b hb ne
    obtain ⟨p,hp,ap⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨q,hq,bq⟩ := Finset.mem_biUnion.mp hb
    by_cases eq : p=q
    · subst q
      exact (hc p hp).2.2.2 a ap b bq ne
    · obtain ⟨u,v,e⟩ := cop p hp q hq eq
      obtain ⟨c,ep⟩ := ((hc p hp).2.2.1 a ap).2.2.2
      obtain ⟨d,eq'⟩ := ((hc q hq).2.2.1 b bq).2.2.2
      refine ⟨u*c,v*d,?_⟩
      calc
        _ = u*(a*c)+v*(b*d) := by ring
        _ = 1 := by rw [← ep,← eq']; exact e
  · intro z hz
    obtain ⟨p,hp,zp⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨_,_,pos,div⟩ := (hc p hp).2.2.1 z zp
    refine ⟨p,⟨hp,div⟩,?_⟩
    rintro q ⟨hq,zq⟩
    by_contra ne
    exact (not_isUnit_of_natDegree_pos z pos) ((cop q hq p hp ne).isUnit_of_dvd' zq div)

end ANTLocal.Ch20.EqualDegreeOutput
end

@[expose] public section
open scoped BigOperators
namespace ANTLocal.Ch20.EqualDegreeOutput

/-- Number of factors assigned to the true side by a split mask. -/
def maskCount {n : ℕ} (mask : Fin n → Bool) : ℚ :=
  ∑ i, if mask i then 1 else 0

/-- The two squared block cardinalities after one split. -/
def maskSquare {n : ℕ} (mask : Fin n → Bool) : ℚ :=
  (maskCount mask) ^ 2 + ((n : ℚ) - maskCount mask) ^ 2

private theorem maskCount_cons {n : ℕ} (b : Bool) (mask : Fin n → Bool) :
    maskCount (Fin.cons b mask) = (if b then 1 else 0) + maskCount mask := by
  unfold maskCount
  rw [Fin.sum_univ_succ]
  rfl

/-- Exact second moment for a uniform independent fair mask. -/
theorem maskSquare_sum (n : ℕ) :
    (∑ mask : Fin n → Bool, maskSquare mask) =
      (2 : ℚ) ^ n * ((n : ℚ) ^ 2 + n) / 2 := by
  induction n with
  | zero =>
      simp [maskSquare, maskCount]
  | succ n ih =>
      let E : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
        Fin.consEquiv (fun _ => Bool)
      have changeVars :
          (∑ mask : Fin (n + 1) → Bool, maskSquare mask) =
            ∑ x : Bool × (Fin n → Bool), maskSquare (Fin.cons x.1 x.2) :=
        (Equiv.sum_comp E maskSquare).symm
      have count : Fintype.card (Fin n → Bool) = 2 ^ n := by
        simp
      calc
        (∑ mask : Fin (n + 1) → Bool, maskSquare mask) =
            ∑ x : Bool × (Fin n → Bool), maskSquare (Fin.cons x.1 x.2) := changeVars
        _ = ∑ b : Bool, ∑ mask : Fin n → Bool, maskSquare (Fin.cons b mask) :=
          Fintype.sum_prod_type _
        _ = ∑ mask : Fin n → Bool, (2 * maskSquare mask + (2 * (n : ℚ) + 2)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro mask _
          rw [Fintype.sum_bool]
          simp only [maskSquare, maskCount_cons, if_true, Bool.false_eq_true, if_false,
            Nat.cast_succ]
          ring
        _ = (2 : ℚ) ^ (n + 1) * (((n + 1 : ℕ) : ℚ) ^ 2 + (n + 1 : ℕ)) / 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
            Finset.card_univ, count]
          simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_succ, pow_succ]
          ring

/-- Averaging the child potential gives (n² + n) / 2. -/
theorem maskSquare_mean (n : ℕ) :
    (∑ mask : Fin n → Bool, maskSquare mask) / (2 : ℚ) ^ n =
      ((n : ℚ) ^ 2 + n) / 2 := by
  rw [maskSquare_sum, mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]

/-- A nonterminal block loses at least one quarter of its squared potential
on average. Singleton descendants may be omitted from the budget. -/
theorem maskSquare_contraction (n : ℕ) (hn : 2 ≤ n) :
    (∑ mask : Fin n → Bool, maskSquare mask) / (2 : ℚ) ^ n ≤ 3 / 4 * (n : ℚ) ^ 2 := by
  rw [maskSquare_mean]
  have h : (2 : ℚ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show (0 : ℚ) ≤ n by positivity)]

/-- The same contraction for squared polynomial degrees when every
irreducible in the block has the common degree k. -/
theorem maskSquare_degree_contraction (n k : ℕ) (hn : 2 ≤ n) :
    (∑ mask : Fin n → Bool,
      (((k : ℚ) * maskCount mask) ^ 2 + ((k : ℚ) * ((n : ℚ) - maskCount mask)) ^ 2)) /
        (2 : ℚ) ^ n ≤ 3 / 4 * ((k : ℚ) * n) ^ 2 := by
  have eq : (∑ mask : Fin n → Bool,
      (((k : ℚ) * maskCount mask) ^ 2 + ((k : ℚ) * ((n : ℚ) - maskCount mask)) ^ 2)) =
      (k : ℚ) ^ 2 * ∑ mask : Fin n → Bool, maskSquare mask := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun mask _ => by unfold maskSquare; ring)
  rw [eq, mul_div_assoc]
  calc
    _ ≤ (k : ℚ) ^ 2 * (3 / 4 * (n : ℚ) ^ 2) :=
      mul_le_mul_of_nonneg_left (maskSquare_contraction n hn) (by positivity)
    _ = _ := by ring

/-- A nonzero - degree EDF input contains at least one irreducible block. -/
theorem equalDegree_factorCount_pos {F : Type*} [Field F] (f : Polynomial F) (k : ℕ)
    (hm : f.Monic) (hs : Squarefree f) (hp : 0 < f.natDegree) (hk : 0 < k)
    (each : ∀ g : Polynomial F, Irreducible g → g ∣ f → g.natDegree = k) :
    0 < f.natDegree / k := by
  obtain ⟨_, factors, _, _, _, _, hd⟩ := encoded_equal_degree_factors f k hm hs each
  have len : 0 < factors.length := by
    by_contra h
    have he : factors.length = 0 := Nat.eq_zero_of_not_pos h
    simp [he] at hd
    exact (Nat.ne_of_gt hp) hd.symm
  have hkn : k ≤ f.natDegree := by
    rw [← hd]
    exact Nat.le_mul_of_pos_right k len
  exact (Nat.one_le_div_iff hk).2 hkn

end ANTLocal.Ch20.EqualDegreeOutput
end

@[expose] public section
namespace ANTLocal.Ch20.EqualDegreeOutput

open Polynomial ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.RIP

/-- Fill a caller - supplied field buffer with uniform independent coefficients.
Register 61 stores the base, register 60 the exclusive end, register 62 zero,
and registers 63 and 64 are the only natural scratch. -/
def drawWindowCode (entry exit : ℕ) : RandomFieldRAM.Program :=
  [.deterministic (.natConst 63 1), .deterministic (.natAdd 64 61 62),
   .deterministic (.branchNatLt 64 60 (entry + 3) exit), .uniform 64,
   .deterministic (.natAdd 64 64 63), .deterministic (.jump (entry + 2))]

def drawWindowFields {F : Type*} {j : ℕ} (old : ℕ → F) (base : ℕ)
    (c : Fin j → F) (i : ℕ) : F :=
  if h : base ≤ i ∧ i < base + j then c ⟨i - base, by omega⟩ else old i

private theorem drawWindowFields_snoc {F : Type*} {j : ℕ}
    (old : ℕ → F) (base : ℕ) (c : Fin j → F) (x : F) :
    Function.update (drawWindowFields old base c) (base + j) x =
      drawWindowFields old base (Fin.snoc c x) := by
  funext i
  by_cases eq : i = base + j
  · subst i
    rw [Function.update_self]
    unfold drawWindowFields
    rw [dif_pos (by omega)]
    have last : (⟨base + j - base, by omega⟩ : Fin (j + 1)) = Fin.last j := by
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    rw [last, Fin.snoc_last]
  · rw [Function.update_of_ne eq]
    by_cases inside : base ≤ i ∧ i < base + j
    · simp only [drawWindowFields, dif_pos inside,
        dif_pos (show base ≤ i ∧ i < base + (j + 1) by omega)]
      exact (Fin.snoc_castSucc (α := fun _ : Fin (j + 1) => F) x c
        (⟨i - base, by omega⟩ : Fin j)).symm
    · have outside : ¬(base ≤ i ∧ i < base + (j + 1)) := by omega
      simp only [drawWindowFields, dif_neg inside, dif_neg outside]

def drawWindowPeak (before base n : ℕ) : ℕ :=
  if n = 0 then before else max before (base + n)

private theorem drawWindowPeak_succ (before base j : ℕ) :
    max (drawWindowPeak before base j) (base + j + 1) =
      drawWindowPeak before base (j + 1) := by
  by_cases zj : j = 0
  · subst j
    simp [drawWindowPeak]
  · simp [drawWindowPeak, zj, max_assoc, Nat.add_assoc]

private theorem drawWindow_fetch {code : RandomFieldRAM.Program} {i : ℕ}
    {op : FieldRAM.Instr} (h : code[i]? = some (.deterministic op)) :
    (RandomFieldRAM.deterministicCode code)[i]? = some op := by
  simp [RandomFieldRAM.deterministicCode, List.getElem?_map, h]

def atDrawWindow {F : Type*} {j : ℕ} (s : FieldRAM.State F)
    (entry base : ℕ) (c : Fin j → F) : FieldRAM.State F :=
  { s with
    pc := entry + 2
    naturals := Function.update (Function.update s.naturals 63 1) 64 (base + j)
    fields := drawWindowFields s.fields base c
    fieldSpace := drawWindowPeak s.fieldSpace base j }

private theorem drawWindowCycle {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s : FieldRAM.State F)
    (entry exit base d j n : ℕ) (c : Fin j → F)
    (live : s.status = .running) (limit : s.naturals 60 = base + d) (hi : j < d)
    (fetch : ∀ i < 6, code[entry + i]? = (drawWindowCode entry exit)[i]?) :
    advance code 4 (PMF.pure (atDrawWindow s entry base c, n)) =
      (PMF.uniformOfFintype F).map (fun x => (atDrawWindow s entry base (Fin.snoc c x), n + 1)) := by
  let a := {(atDrawWindow s entry base c) with pc := entry + 3}
  let b (x : F) := FieldRAM.nextField a (base + j) x [] 0
  let e (x : F) := {(atDrawWindow s entry base (Fin.snoc c x)) with pc := entry + 5}
  have h2 : code[entry + 2]? = some (.deterministic (.branchNatLt 64 60 (entry + 3) exit)) :=
    fetch 2 (by decide)
  have h3 : code[entry + 3]? = some (.uniform 64) := fetch 3 (by decide)
  have h4 : code[entry + 4]? = some (.deterministic (.natAdd 64 64 63)) := fetch 4 (by decide)
  have h5 : code[entry + 5]? = some (.deterministic (.jump (entry + 2))) := fetch 5 (by decide)
  have enter : countedRandomStep code (atDrawWindow s entry base c, n) = PMF.pure (a, n) := by
    rw [counted_deterministic (s := atDrawWindow s entry base c) live h2]
    simp [a, atDrawWindow, FieldRAM.step, live, drawWindow_fetch h2, limit, hi]
  have pick : countedRandomStep code (a, n) = (PMF.uniformOfFintype F).map (fun x => (b x, n + 1)) := by
    simp [countedRandomStep, RandomFieldRAM.step, a, b, atDrawWindow, live, h3,
      PMF.map_comp, Function.comp_def]
  have inc (x : F) : countedRandomStep code (b x, n + 1) = PMF.pure (e x, n + 1) := by
    have pc : (b x).pc = entry + 4 := by simp [b, a, FieldRAM.nextField, FieldRAM.touch]
    have fr : code[(b x).pc]? = some (.deterministic (.natAdd 64 64 63)) := by rwa [pc]
    rw [counted_deterministic (s := b x) live fr]
    simp [FieldRAM.step, live, drawWindow_fetch h4, b, a, e, atDrawWindow,
      FieldRAM.nextField, FieldRAM.touch, FieldRAM.nextNat, drawWindowFields_snoc,
      Function.update_idem, drawWindowPeak_succ, ← Nat.add_assoc]
  have jmp (x : F) : countedRandomStep code (e x, n + 1) =
      PMF.pure (atDrawWindow s entry base (Fin.snoc c x), n + 1) := by
    rw [counted_deterministic (s := e x) live h5]
    simp [FieldRAM.step, live, drawWindow_fetch h5, e, atDrawWindow]
  simp only [show (4 : ℕ) = 0 + 1 + 1 + 1 + 1 by decide, advance_succ, advance_zero,
    PMF.pure_bind, enter, pick, PMF.bind_map, PMF.bind_bind]
  have kin : countedRandomStep code ∘ (fun x => (b x, n + 1)) =
      PMF.pure ∘ (fun x => (e x, n + 1)) := funext inc
  rw [kin]
  simp only [Function.comp_apply, PMF.pure_bind, jmp]
  rw [← PMF.bind_pure_comp]
  rfl

def drawnWindow {F : Type*} {d : ℕ} (s : FieldRAM.State F)
    (entry exit base : ℕ) (c : Fin d → F) : FieldRAM.State F :=
  { atDrawWindow s entry base c with pc := exit }

private theorem drawWindowStart {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s : FieldRAM.State F)
    (entry exit base n : ℕ) (pc : s.pc = entry) (live : s.status = .running)
    (source : s.naturals 61 = base) (zero : s.naturals 62 = 0)
    (fetch : ∀ i < 6, code[entry + i]? = (drawWindowCode entry exit)[i]?) :
    advance code 2 (PMF.pure (s, n)) =
      PMF.pure (atDrawWindow s entry base (fun i : Fin 0 => Fin.elim0 i), n) := by
  have f0 : code[entry]? = some (.deterministic (.natConst 63 1)) :=
    by simpa [drawWindowCode] using fetch 0 (by decide)
  have f1 : code[entry + 1]? = some (.deterministic (.natAdd 64 61 62)) := fetch 1 (by decide)
  have k0 : code[s.pc]? = some (.deterministic (.natConst 63 1)) := pc ▸ f0
  let z := FieldRAM.nextNat s 63 1
  have step0 : (FieldRAM.step (RandomFieldRAM.deterministicCode code) s) = z := by
    simp [FieldRAM.step, live, drawWindow_fetch k0, z]
  have k1 : code[z.pc]? = some (.deterministic (.natAdd 64 61 62)) :=
    by simpa [z, FieldRAM.nextNat, pc] using f1
  have step1 : (FieldRAM.step (RandomFieldRAM.deterministicCode code) z) =
      atDrawWindow s entry base (fun i : Fin 0 => Fin.elim0 i) := by
    simp [FieldRAM.step, z, FieldRAM.nextNat, live, drawWindow_fetch f1, atDrawWindow,
      drawWindowPeak, pc, Nat.add_assoc, source, zero]
    funext i
    simp [drawWindowFields, show ¬(base ≤ i ∧ i < base) by omega]
  simp only [show (2 : ℕ) = 0 + 1 + 1 by decide, advance_succ, advance_zero, PMF.pure_bind]
  rw [counted_deterministic live k0, step0, PMF.pure_bind, counted_deterministic (s := z) live k1, step1]

private theorem drawWindowLoop {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s : FieldRAM.State F)
    (entry exit base d j n : ℕ) (pc : s.pc = entry) (live : s.status = .running)
    (source : s.naturals 61 = base) (zero : s.naturals 62 = 0)
    (limit : s.naturals 60 = base + d) (hj : j ≤ d)
    (fetch : ∀ i < 6, code[entry + i]? = (drawWindowCode entry exit)[i]?) :
    advance code (2 + 4 * j) (PMF.pure (s, n)) =
      (drawCoefficients F j).map (fun c => (atDrawWindow s entry base c, n + j)) := by
  induction j with
  | zero => simpa [drawCoefficients, PMF.pure_map] using
      drawWindowStart code s entry exit base n pc live source zero fetch
  | succ j ih =>
    rw [show 2 + 4 * (j + 1)= (2 + 4 * j) + 4 by omega, advance_add, ih (by omega),
      ← PMF.bind_pure_comp, advance_bind, drawCoefficients, PMF.map_bind]
    congr 1
    funext c
    rw [Function.comp_apply, drawWindowCycle code s entry exit base d j (n + j) c live limit (by omega) fetch,
      PMF.map_comp]
    rfl

private theorem drawWindowEnd {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s : FieldRAM.State F)
    (entry exit base d n : ℕ) (c : Fin d → F)
    (live : s.status = .running) (limit : s.naturals 60 = base + d)
    (fetch : ∀ i < 6, code[entry + i]? = (drawWindowCode entry exit)[i]?) :
    advance code 1 (PMF.pure (atDrawWindow s entry base c, n)) =
      PMF.pure (drawnWindow s entry exit base c, n) := by
  have f2 : code[entry + 2]? =
      some (.deterministic (.branchNatLt 64 60 (entry + 3) exit)) := fetch 2 (by decide)
  have step : FieldRAM.step (RandomFieldRAM.deterministicCode code) (atDrawWindow s entry base c) =
      drawnWindow s entry exit base c := by
    simp [atDrawWindow, drawnWindow, FieldRAM.step, live, drawWindow_fetch f2, limit]
  change advance code (0 + 1) (PMF.pure (atDrawWindow s entry base c, n)) = _
  simp only [advance_succ, advance_zero, PMF.pure_bind]
  rw [counted_deterministic (s := atDrawWindow s entry base c) live f2, step]

/-- Exact law of an actual counted sampler, including all original field cells
outside the window, no arithmetic charge, and its cumulative draw count. -/
theorem drawWindowCode_law {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s : FieldRAM.State F)
    (entry exit base d n : ℕ) (pc : s.pc = entry) (live : s.status = .running)
    (source : s.naturals 61 = base) (zero : s.naturals 62 = 0)
    (limit : s.naturals 60 = base + d)
    (fetch : ∀ i < 6, code[entry + i]? = (drawWindowCode entry exit)[i]?) :
    advance code (4 * d + 3) (PMF.pure (s, n)) =
      (PMF.uniformOfFintype (Fin d → F)).map (fun c => (drawnWindow s entry exit base c, n + d)) := by
  rw [show 4 * d + 3 = (2 + 4 * d) + 1 by omega, advance_add,
    drawWindowLoop code s entry exit base d d n pc live source zero limit le_rfl fetch,
    ← drawCoefficients_uniform F d, ← PMF.bind_pure_comp, advance_bind]
  congr 1
  funext c
  exact drawWindowEnd code s entry exit base d (n + d) c live limit fetch

theorem drawnWindow_cells {F : Type*} {d : ℕ} (s : FieldRAM.State F)
    (entry exit base : ℕ) (c : Fin d → F) :
    (∀ i : Fin d, (drawnWindow s entry exit base c).fields (base + i.val) = c i) ∧
      (∀ i, i < base ∨ base + d ≤ i → (drawnWindow s entry exit base c).fields i = s.fields i) := by
  constructor
  · intro i
    change drawWindowFields s.fields base c (base + i.val) = c i
    unfold drawWindowFields
    have hi := i.isLt
    rw [dif_pos (by omega)]
    congr 1
    apply Fin.ext
    simp
  · intro i outside
    change drawWindowFields s.fields base c i = s.fields i
    unfold drawWindowFields
    rw [dif_neg (by omega)]

theorem drawnWindow_controls {F : Type*} {d : ℕ} (s : FieldRAM.State F)
    (entry exit base : ℕ) (c : Fin d → F) :
    let t := drawnWindow s entry exit base c
    t.pc = exit ∧ t.status = s.status ∧ t.fieldOps = s.fieldOps ∧
      t.fieldSpace = drawWindowPeak s.fieldSpace base d ∧
      (∀ i, i ≠ 63 → i ≠ 64 → t.naturals i = s.naturals i) := by
  simp [drawnWindow, atDrawWindow]
  intro i h63 h64
  rw [Function.update_of_ne h64, Function.update_of_ne h63]

end ANTLocal.Ch20.EqualDegreeOutput
end
