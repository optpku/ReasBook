/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFCosets
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch15
attribute [local instance] Classical.propDecidable
instance sourceSEFUnitsSingleton (n : ℕ) [NeZero n] : MeasurableSingletonClass (ZMod n)ˣ := by
  constructor
  intro γ
  have hm : Measurable (Units.val : (ZMod n)ˣ → ZMod n) :=
    measurable_iff_comap_le.mpr le_rfl
  convert hm (measurableSet_singleton (γ : ZMod n)) using 1
  ext u
  simp only [Set.mem_singleton_iff, Set.mem_preimage]
  exact ⟨congrArg Units.val, Units.ext⟩

/-- A concrete deterministic valid-kernel selection, used only to fix the mathematical output law.
The efficient implementation theorem uses Gaussian elimination; the root law does not depend on which
valid support is selected. No square-root oracle is used in selecting the support. -/
def sourceSEFKernelWitness (N d : ℕ) (rows : Fin N → Fin d → ℤ) : Finset (Fin N) :=
  ((Finset.univ.powerset.filter (fun J : Finset (Fin N) =>
    J.Nonempty ∧ ∀ j : Fin d, Even (∑ i ∈ J, rows i j))).toList).headD ∅

theorem sourceSEFKernelWitness_spec (N d : ℕ) (hd : d < N) (rows : Fin N → Fin d → ℤ) :
    (sourceSEFKernelWitness N d rows).Nonempty ∧
      ∀ j : Fin d, Even (∑ i ∈ sourceSEFKernelWitness N d rows, rows i j) := by
  classical
  let v : Fin N → Fin d → ZMod 2 := fun i j => (rows i j : ZMod 2)
  have hdep : ¬ LinearIndependent (ZMod 2) v := by
    intro h
    have hdim := h.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at hdim
    omega
  obtain ⟨c, hc, ⟨i, hi⟩⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let J := Finset.univ.filter (fun i => c i ≠ 0)
  have hJ : J.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hcoeff (i : Fin N) (h : c i ≠ 0) : c i = 1 := by
    generalize he : c i = a at h ⊢
    fin_cases a
    · exact (h rfl).elim
    · rfl
  have heven (j : Fin d) : Even (∑ i ∈ J, rows i j) := by
    apply even_iff_two_dvd.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    rw [Int.cast_sum]
    have hj := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj
    rw [Finset.sum_filter]
    convert hj using 1
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : c l = 0
    · simp [v, hl]
    · simp [v, hl, hcoeff l hl]
  let s := Finset.univ.powerset.filter (fun J : Finset (Fin N) =>
    J.Nonempty ∧ ∀ j : Fin d, Even (∑ i ∈ J, rows i j))
  have hs : J ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ J), hJ, heven⟩
  have hls : s.toList ≠ [] := List.ne_nil_of_mem (Finset.mem_toList.mpr hs)
  have hhead : s.toList.headD ∅ ∈ s.toList := by
    cases hab : s.toList with
    | nil => exact (hls hab).elim
    | cons a as => simp
  exact (Finset.mem_filter.mp (Finset.mem_toList.mp hhead)).2

def sourceSEFPrimeAt (y : ℕ) (j : Fin (sourceSEFFactorBase y).card) : ℕ :=
  (sourceSEFFactorBase y).orderEmbOfFin rfl j

theorem sourceSEFPrimeAt_mem (y : ℕ) (j : Fin (sourceSEFFactorBase y).card) :
    sourceSEFPrimeAt y j ∈ sourceSEFFactorBase y := by
  unfold sourceSEFPrimeAt
  apply Finset.orderEmbOfFin_mem

def sourceSEFPrimeUnit (n y : ℕ) [NeZero n] (hvalid : SourceSEFValid n y)
    (j : Fin (sourceSEFFactorBase y).card) : (ZMod n)ˣ :=
  ZMod.unitOfCoprime (sourceSEFPrimeAt y j) (by
    have h := Finset.mem_filter.mp (sourceSEFPrimeAt_mem y j)
    exact h.2.coprime_iff_not_dvd.mpr (hvalid.2.2.2.2.2 _ h.2
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp h.1))))

/-- u is the square alpha_i^2; delta is kept fixed. -/
def sourceSEFExponents (n y : ℕ) [NeZero n] (δ u : (ZMod n)ˣ)
    (j : Fin (sourceSEFFactorBase y).card) : ℤ :=
  (((u * δ : (ZMod n)ˣ) : ZMod n).val.factorization (sourceSEFPrimeAt y j) : ℤ)

def sourceSEFRow (n y : ℕ) [NeZero n] (δ u : (ZMod n)ˣ) :
    Fin ((sourceSEFFactorBase y).card + 1) → ℤ :=
  Fin.snoc (sourceSEFExponents n y δ u) 1

def sourceSEFSupport (n y N : ℕ) [NeZero n] (δ : (ZMod n)ˣ)
    (squares : Fin N → (ZMod n)ˣ) : Finset (Fin N) :=
  sourceSEFKernelWitness N ((sourceSEFFactorBase y).card + 1)
    (fun i => sourceSEFRow n y δ (squares i))

def sourceSEFBeta (n y N : ℕ) [NeZero n] (hvalid : SourceSEFValid n y)
    (δ : (ZMod n)ˣ) (squares : Fin N → (ZMod n)ˣ) (J : Finset (Fin N)) : (ZMod n)ˣ :=
  (∏ j : Fin (sourceSEFFactorBase y).card,
    (sourceSEFPrimeUnit n y hvalid j) ^ ((∑ i ∈ J, sourceSEFExponents n y δ (squares i) j) / 2)) *
    δ ^ (-((J.card : ℤ) / 2))

def sourceSEFGamma (n y N : ℕ) [NeZero n] (hvalid : SourceSEFValid n y)
    (δ : (ZMod n)ˣ) (alphas : Fin N → (ZMod n)ˣ) : (ZMod n)ˣ :=
  let squares := fun i => (alphas i)^2
  let J := sourceSEFSupport n y N δ squares
  (∏ i ∈ J, alphas i) / sourceSEFBeta n y N hvalid δ squares J

theorem sourceSEFSmoothUnits_nonempty (n y : ℕ) [NeZero n] (hn : 1 < n) :
    (sourceSEFSmoothUnits n y).Nonempty := by
  refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  change sourceSEFSmooth y (1 : ZMod n).val
  rw [ZMod.val_one'' hn.ne']
  simp [sourceSEFSmooth]

theorem sourceSEFRootSet_nonempty (n : ℕ) [NeZero n] : (sourceSEFRootSet n).Nonempty :=
  ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

def sourceSEFRootLaw (n y : ℕ) [NeZero n] (hvalid : SourceSEFValid n y) : PMF (ZMod n)ˣ :=
  (sourceSEFRelationsLaw ((sourceSEFFactorBase y).card + 2)
    (sourceSEFSmoothUnits n y) (sourceSEFSmoothUnits_nonempty n y hvalid.1)).map
      (fun o => sourceSEFGamma n y ((sourceSEFFactorBase y).card + 2) hvalid o.1.val o.2.1)

def sourceSEFFactorOrFailure (n : ℕ) [NeZero n] (γ : (ZMod n)ˣ) : ℤ :=
  if γ = 1 ∨ γ = -1 then -1 else (Nat.gcd (((γ : ZMod n)-1).val) n : ℤ)

def sourceSEFOutputLaw (n y : ℕ) [NeZero n] (hvalid : SourceSEFValid n y) : PMF ℤ :=
  (sourceSEFRootLaw n y hvalid).map (sourceSEFFactorOrFailure n)

def sourceSEFValidOutput (n : ℕ) (out : List ℤ) : Prop :=
  out = [-1] ∨ ∃ factor : ℕ, 1 < factor ∧ factor < n ∧ factor ∣ n ∧ out = [(factor : ℤ)]

end AntStatements.Ch15

namespace AntStatements.Ch15
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem sourceSEFRelation_reconstruct (n y : ℕ) [NeZero n] (hv : SourceSEFValid n y)
    (a δ : (ZMod n)ˣ) (ha : a^2*δ ∈ sourceSEFSmoothUnits n y) :
    a^2*δ = ∏ j : Fin (sourceSEFFactorBase y).card,
      (sourceSEFPrimeUnit n y hv j) ^ sourceSEFExponents n y δ (a^2) j := by
  classical
  let v : ZMod n := ((a^2*δ : (ZMod n)ˣ) : ZMod n)
  let m := v.val
  have hm : sourceSEFSmooth y m := (Finset.mem_filter.mp ha).2
  let P := sourceSEFFactorBase y
  let e : Fin P.card ↪ ℕ := (P.orderEmbOfFin rfl).toEmbedding
  have he (j : Fin P.card) : sourceSEFPrimeAt y j = e j := rfl
  have hmap : Finset.univ.map e = P := Finset.map_orderEmbOfFin_univ P rfl
  let f (p : ℕ) := p ^ m.factorization p
  have hprod : (∏ j : Fin P.card, f (sourceSEFPrimeAt y j)) = m := by
    simp only [he]
    calc
      (∏ j : Fin P.card, f (e j)) = ∏ p ∈ Finset.univ.map e, f p :=
        (Finset.prod_map _ _ _).symm
      _ = ∏ p ∈ P, f p := by rw [hmap]
      _ = ∏ p ∈ m.primeFactors, f p := by
        symm
        apply Finset.prod_subset
        · intro p hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hm.2 p hp)),
            Nat.prime_of_mem_primeFactors hp⟩
        · intro p hp hn
          change p ^ m.factorization p = 1
          rw [show m.factorization p = 0 from Finsupp.notMem_support_iff.mp hn, pow_zero]
      _ = m := (Nat.prod_primeFactors_pow_factorization hm.1.ne').symm
  apply Units.ext
  have hc : (m : ZMod n) = v := ZMod.natCast_zmod_val v
  change v = _
  rw [← hc, ← hprod]
  change (↑(∏ j : Fin P.card, f (sourceSEFPrimeAt y j)) : ZMod n) =
    Units.coeHom (ZMod n) (∏ j : Fin P.card,
      sourceSEFPrimeUnit n y hv j ^ sourceSEFExponents n y δ (a^2) j)
  rw [map_prod, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro j _
  change (↑(f (sourceSEFPrimeAt y j)) : ZMod n) =
    ↑(sourceSEFPrimeUnit n y hv j ^ sourceSEFExponents n y δ (a^2) j)
  simp only [f, Nat.cast_pow, sourceSEFExponents, zpow_natCast, Units.val_pow_eq_pow_val,
    sourceSEFPrimeUnit, ZMod.coe_unitOfCoprime]
  rfl

theorem sourceSEF_selected_gamma_sq_eq_one (n y : ℕ) [NeZero n] (hv : SourceSEFValid n y)
    (δ : (ZMod n)ˣ)
    (a : Fin ((sourceSEFFactorBase y).card + 2) → (ZMod n)ˣ)
    (J : Finset (Fin ((sourceSEFFactorBase y).card+2)))
    (hrow : ∀ j, Even (∑ i ∈ J, sourceSEFRow n y δ ((a i)^2) j))
    (ha : ∀ i, (a i)^2*δ ∈ sourceSEFSmoothUnits n y) :
    ((∏ i ∈ J, a i) / sourceSEFBeta n y _ hv δ (fun i => (a i)^2) J)^2 = 1 := by
  let k := (sourceSEFFactorBase y).card
  let N := k+2
  let rows (i : Fin N) (j : Fin k) : ℤ := sourceSEFExponents n y δ ((a i)^2) j
  let x := ∏ i ∈ J, a i
  let π (j : Fin k) := sourceSEFPrimeUnit n y hv j
  let β := sourceSEFBeta n y N hv δ (fun i => (a i)^2) J
  have hrowE (j : Fin k) : Even (∑ i ∈ J, rows i j) := by
    simpa only [sourceSEFRow, Fin.snoc_castSucc, rows] using hrow j.castSucc
  have hcardE : Even (J.card : ℤ) := by
    have hlast (i : Fin N) : sourceSEFRow n y δ ((a i)^2) (Fin.last k) = 1 := by
      unfold sourceSEFRow
      exact @Fin.snoc_last _ (fun _ => ℤ) (1 : ℤ) (sourceSEFExponents n y δ ((a i)^2))
    simpa only [hlast, Finset.sum_const, nsmul_eq_mul, mul_one] using hrow (Fin.last k)
  have half (q : ℤ) (hq : Even q) : q / 2 * 2 = q :=
    Int.ediv_mul_cancel (even_iff_two_dvd.mp hq)
  have hprod : x^2 * δ^J.card = ∏ j : Fin k, π j ^ (∑ i ∈ J, rows i j) := by
    unfold x
    rw [← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    calc
      _ = ∏ i ∈ J, ∏ j : Fin k, π j ^ rows i j :=
        Finset.prod_congr rfl fun i _ => sourceSEFRelation_reconstruct n y hv (a i) δ (ha i)
      _ = _ := by
        rw [Finset.prod_comm]
        apply Finset.prod_congr rfl
        intro j _
        clear x β hrowE hcardE hrow
        induction J using Finset.induction_on with
        | empty => simp
        | insert i J hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih]
  have hb : β^2 * δ^J.card = ∏ j : Fin k, π j ^ (∑ i ∈ J, rows i j) := by
    have hh (j : Fin k) : (π j ^ ((∑ i ∈ J, rows i j)/2)) ^ 2 =
        π j ^ (∑ i ∈ J, rows i j) := by
      rw [← zpow_natCast, ← zpow_mul]
      change π j ^ ((∑ i ∈ J, rows i j)/2 * (2:ℤ)) = _
      rw [half _ (hrowE j)]
    have hc : (δ ^ (-((J.card : ℤ)/2)))^2 * δ^J.card = 1 := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_add, neg_mul]
      change δ ^ (-((J.card : ℤ)/2 * (2:ℤ)) + (J.card:ℤ)) = 1
      rw [half _ hcardE]
      simp
    change ((∏ j : Fin k, π j ^ ((∑ i ∈ J, rows i j)/2)) *
      δ ^ (-((J.card : ℤ)/2)))^2 * δ^J.card = _
    rw [mul_pow, mul_assoc, hc, mul_one, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => hh j
  have hxb : x^2 = β^2 := mul_right_cancel (hprod.trans hb.symm)
  change (x/β)^2 = 1
  rw [div_pow, hxb, div_self']

theorem sourceSEFGamma_sq_eq_one (n y : ℕ) [NeZero n] (hv : SourceSEFValid n y)
    (δ : (ZMod n)ˣ)
    (a : Fin ((sourceSEFFactorBase y).card + 2) → (ZMod n)ˣ)
    (ha : ∀ i, (a i)^2*δ ∈ sourceSEFSmoothUnits n y) :
    (sourceSEFGamma n y ((sourceSEFFactorBase y).card+2) hv δ a)^2 = 1 := by
  apply sourceSEF_selected_gamma_sq_eq_one n y hv δ a _ _ ha
  exact (sourceSEFKernelWitness_spec _ _ (by omega) _).2

end AntStatements.Ch15
