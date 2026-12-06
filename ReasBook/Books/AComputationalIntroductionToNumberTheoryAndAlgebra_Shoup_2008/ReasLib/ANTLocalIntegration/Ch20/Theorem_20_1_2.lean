/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Theorem_19_2_8
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_1_2
public import Mathlib.Algebra.Polynomial.FieldDivision
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal


open scoped ENNReal
open ANTLocal.Computation ANTLocal.Ch19 Polynomial
namespace ANTLocal.Ch20.UniformLinear

def linearSampler : RandomFieldRAM.Program :=
  [.uniform 2, .deterministic (.fieldConst 0 1), .deterministic (.natConst 0 0),
   .deterministic (.natConst 1 2), .deterministic .halt]
private def input (F : Type*) [Fintype F] : FieldRAM.Input F := ⟨[1,Fintype.card F],[]⟩
private def drawn {F : Type*} [Field F] [Fintype F] (a : F) : FieldRAM.State F :=
  FieldRAM.nextField (FieldRAM.initial (input F)) 0 a [] 0
private noncomputable def tailState {F : Type*} [Field F] [Fintype F] (a : F) (k : ℕ) :=
  (FieldRAM.step (RandomFieldRAM.deterministicCode linearSampler))^[k] (drawn a)
private theorem tail_character {F : Type*} [Field F] [Fintype F] (a : F) (k : ℕ) :
    let s := tailState a k
    s.pc = min (k+1) 4 ∧ s.status = (if k < 4 then .running else .done) ∧
      s.fieldOps = 0 ∧ s.fieldSpace ≤ 2 ∧
      (4 ≤ k → FieldRAM.readOutput s = ⟨[],[a,1]⟩) := by
  induction k with
  | zero =>
    simp [tailState,drawn,FieldRAM.nextField,FieldRAM.touch,FieldRAM.initial,input]
  | succ k ih =>
    by_cases hk : k < 4
    · interval_cases k <;> simp [tailState,drawn,FieldRAM.nextField,FieldRAM.nextNat,FieldRAM.touch,
        FieldRAM.initial,input,Function.iterate_succ_apply,FieldRAM.step,
        RandomFieldRAM.deterministicCode,linearSampler,FieldRAM.readOutput,List.ofFn_succ]
    · have hs : (tailState a k).status = .done := by simpa [hk] using ih.2.1
      have he : tailState a (k+1) = tailState a k := by
        unfold tailState
        rw [Function.iterate_succ_apply']
        change FieldRAM.step _ (tailState a k) = _
        change FieldRAM.step _ (tailState a k) = tailState a k
        simp [FieldRAM.step,hs]
      rw [he]
      simpa [show ¬k+1<4 by omega, hk,show min (k+1) 4 = 4 by omega,
        show min (k+1+1) 4 = 4 by omega,show 4 ≤ k by omega,show 4 ≤ k+1 by omega] using ih
private theorem counted_tail {F : Type*} [Field F] [Fintype F] (a : F) (k : ℕ) :
    countedRandomStep linearSampler (tailState a k,1) = PMF.pure (tailState a (k+1),1) := by
  have h := tail_character a k
  have hnext : tailState a (k+1) = FieldRAM.step _ (tailState a k) :=
    Function.iterate_succ_apply' ..
  rw [hnext]
  unfold countedRandomStep RandomFieldRAM.step
  change _ = PMF.pure (FieldRAM.step _ (tailState a k),1)
  by_cases hk : k < 4
  · have hs : (tailState a k).status = .running := by simpa [hk] using h.2.1
    have hp := h.1
    interval_cases k <;> norm_num at hp <;> simp [hp,hs,linearSampler,PMF.pure_map]
  · have hs : (tailState a k).status = .done := by simpa [hk] using h.2.1
    simp [hs,FieldRAM.step,PMF.pure_map]
private theorem counted_sampler {F : Type*} [Field F] [Fintype F] (k : ℕ) :
    countedRandomRun linearSampler (input F) (k+1) =
      (PMF.uniformOfFintype F).map (fun a ↦ (tailState a k,1)) := by
  induction k with
  | zero =>
    simp [countedRandomRun,countedRandomStep,RandomFieldRAM.step,
      input,linearSampler,FieldRAM.initial,drawn,tailState,PMF.map_comp,Function.comp_def]
  | succ k ih =>
    rw [countedRandomRun,ih,PMF.bind_map]
    have hh : (countedRandomStep linearSampler) ∘ (fun a : F ↦ (tailState a k,1)) =
        PMF.pure ∘ (fun a : F ↦ (tailState a (k+1),1)) := by funext a; exact counted_tail a k
    rw [hh,PMF.bind_pure_comp]
private theorem marginal {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (I : FieldRAM.Input F) (k : ℕ) :
    (countedRandomRun code I k).map Prod.fst = RandomFieldRAM.run code I k := by
  induction k with
  | zero => simp [countedRandomRun,RandomFieldRAM.run,PMF.pure_map]
  | succ k ih =>
    rw [countedRandomRun,RandomFieldRAM.run,PMF.map_bind,← ih,PMF.bind_map]
    congr 1
    funext z
    simp only [countedRandomStep,PMF.map_comp,Function.comp_def]
    exact PMF.map_id _
private theorem sampler_run {F : Type*} [Field F] [Fintype F] (k : ℕ) :
    RandomFieldRAM.run linearSampler (input F) (k+1) =
      (PMF.uniformOfFintype F).map (fun a ↦ tailState a k) := by
  rw [← marginal, counted_sampler,PMF.map_comp]
  rfl
/-- At five instructions and every subsequent fuel the observable law is a
uniformly random constant coefficient, a monic leading coefficient, zero
arithmetic instructions and exactly one uniform-field draw. -/
theorem linearSampler_counted_execution (F : Type*) [Field F] [Fintype F] (k : ℕ) (hk : 5 ≤ k) :
    (countedRandomRun linearSampler (⟨[1,Fintype.card F],[]⟩ : FieldRAM.Input F) k).map
      (fun z ↦ (z.1.status,FieldRAM.readOutput z.1,z.1.fieldOps,z.2)) =
        (PMF.uniformOfFintype F).map (fun a ↦ (FieldRAM.Status.done,
          (⟨[],[a,1]⟩ : FieldRAM.Output F),0,1)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [show (⟨[1,Fintype.card F],[]⟩ : FieldRAM.Input F) = input F from rfl,
    counted_sampler, PMF.map_comp]
  congr 1
  funext a
  obtain ⟨_,hs,ho,_,hout⟩ := tail_character a j
  simp [hs,show ¬j<4 by omega,hout (by omega),ho]
/-- The expected number of source-charged field operations of the whole
degree-one generator, including its uniform field draw. -/
theorem linearSampler_expectedOperations (F : Type*) [Field F] [Fintype F] :
    CountedRandomFieldRAM.expectedOperations linearSampler
      (⟨[1,Fintype.card F],[]⟩ : FieldRAM.Input F) = 1 := by
  classical
  let I := input F
  have h0 : (∑' z : FieldRAM.State F × ℕ, countedRandomRun linearSampler I 0 z *
      (totalFieldOperations z : ℝ≥0∞)) = 0 := by
    simp [countedRandomRun,PMF.pure_apply,totalFieldOperations,FieldRAM.initial,
      ite_mul]
  have hk (k : ℕ) : (∑' z : FieldRAM.State F × ℕ, countedRandomRun linearSampler I (k+1) z *
      (totalFieldOperations z : ℝ≥0∞)) = 1 := by
    let p := countedRandomRun linearSampler I (k+1)
    calc
      _ = ∑' z, p z := by
        apply tsum_congr
        intro z
        by_cases hz : p z = 0
        · change p z * _ = p z
          simp [hz]
        · have hs : z ∈ p.support := hz
          change z ∈ (countedRandomRun linearSampler (input F) (k+1)).support at hs
          rw [counted_sampler,PMF.mem_support_map_iff] at hs
          obtain ⟨a,_,rfl⟩ := hs
          have hop := (tail_character a k).2.2.1
          simp [totalFieldOperations,hop,p]
      _ = 1 := p.tsum_coe
  change (⨆ k : ℕ, ∑' z : FieldRAM.State F × ℕ,
    countedRandomRun linearSampler I k z * (totalFieldOperations z : ℝ≥0∞)) = 1
  apply le_antisymm
  · apply iSup_le
    intro k
    cases k with
    | zero => rw [h0];exact bot_le
    | succ k => rw [hk]
  · rw [← hk 0]
    exact le_iSup (fun k : ℕ ↦ ∑' z : FieldRAM.State F × ℕ,
      countedRandomRun linearSampler I k z * (totalFieldOperations z : ℝ≥0∞)) 1

private def linearOutput {F : Type*} [Field F] (a : F) : FieldRAM.Output F := ⟨[],[a,1]⟩
private noncomputable def linearPolynomialsEquiv (F : Type*) [Field F] :
    F ≃ {f : F[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = 1} where
  toFun a := ⟨X + C a, monic_X_add_C a,
    irreducible_of_degree_eq_one (degree_X_add_C a),natDegree_X_add_C a⟩
  invFun f := f.val.coeff 0
  left_inv a := by simp
  right_inv f := by apply Subtype.ext;exact (f.property.1.eq_X_add_C f.property.2.2).symm
private theorem linearCoefficients {F : Type*} [Field F] (a : F) :
    polynomialCoefficients (X + C a) = [a,1] := by
  simp [polynomialCoefficients,List.ofFn_succ]
open scoped Classical in
private theorem law_at {F : Type*} [Field F] [Fintype F] (k : ℕ)
    (out : FieldRAM.Output F) :
    (∑' s : FieldRAM.State F, if s.status = .done ∧ FieldRAM.readOutput s = out
      then RandomFieldRAM.run linearSampler (input F) (k+1) s else 0) =
      if k < 4 then 0 else ((PMF.uniformOfFintype F).map linearOutput) out := by
  classical
  let p := RandomFieldRAM.run linearSampler (input F) (k+1)
  have hs (s) (h : p s ≠ 0) : ∃ a, tailState a k = s := by
    have h' : s ∈ (RandomFieldRAM.run linearSampler (input F) (k+1)).support := h
    rw [sampler_run, PMF.mem_support_map_iff] at h'
    obtain ⟨a,_,ha⟩ := h'
    exact ⟨a,ha⟩
  by_cases htime : k<4
  · rw [if_pos htime]
    apply ENNReal.tsum_eq_zero.mpr
    intro s
    change (if _ then p s else 0) = 0
    by_cases hz : p s = 0
    · simp [hz]
    · obtain ⟨a,rfl⟩ := hs s hz
      simp [(tail_character a k).2.1,htime]
  · rw [if_neg htime]
    calc
      _ = ∑' s, if out = FieldRAM.readOutput s then p s else 0 := by
        apply tsum_congr
        intro s
        change (if _ then p s else 0) = _
        by_cases hz : p s = 0
        · simp [hz]
        · obtain ⟨a,rfl⟩ := hs s hz
          simp [(tail_character a k).2.1,htime,eq_comm]
      _ = (p.map FieldRAM.readOutput) out := (PMF.map_apply _ _ _).symm
      _ = _ := by
        dsimp [p]
        rw [sampler_run, PMF.map_comp]
        have he : FieldRAM.readOutput ∘ (fun a : F ↦ tailState a k) = linearOutput := by
          funext a
          exact (tail_character a k).2.2.2.2 (by omega)
        rw [he]
private theorem mass_linear {F : Type*} [Field F] [Fintype F] (a : F) :
    ((PMF.uniformOfFintype F).map linearOutput) (linearOutput a) = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  have hinj : Function.Injective (linearOutput (F:=F)) := by
    intro a b h
    simpa [linearOutput] using congrArg FieldRAM.Output.fields h
  rw [PMF.map_apply]
  simp [hinj.eq_iff,PMF.uniformOfFintype_apply]
/-- The original per-polynomial output-probability specification for degree one,
including all execution prefixes and the exact cardinality of the population. -/
theorem linearSampler_uniform (F : Type*) [Field F] [Fintype F] (f : F[X])
    (hm : f.Monic) (hd : f.natDegree=1) :
    RandomFieldRAM.outputProbability linearSampler (⟨[1,Fintype.card F],[]⟩ : FieldRAM.Input F)
      ⟨[],polynomialCoefficients f⟩ =
        1 / (Nat.card {g : F[X] // g.Monic ∧ Irreducible g ∧ g.natDegree=1} : ℝ≥0∞) := by
  classical
  let a := f.coeff 0
  have out : (⟨[],polynomialCoefficients f⟩ : FieldRAM.Output F) = linearOutput a := by
    rw [show polynomialCoefficients f = [a,1] from hm.eq_X_add_C hd ▸ linearCoefficients a]
    rfl
  rw [out,← Nat.card_congr (linearPolynomialsEquiv F),Nat.card_eq_fintype_card,one_div]
  let law (k : ℕ) : ℝ≥0∞ := ∑' s : FieldRAM.State F,
    if s.status = .done ∧ FieldRAM.readOutput s = linearOutput a then
      RandomFieldRAM.run linearSampler (input F) k s else 0
  have hz : law 0 = 0 := by
    simp [law,RandomFieldRAM.run,PMF.pure_apply,FieldRAM.initial,ite_and]
    rintro i hi _ rfl
    contradiction
  have hk (k : ℕ) : law (k+1) = if k<4 then 0 else (Fintype.card F : ℝ≥0∞)⁻¹ := by
    simp only [law,law_at,mass_linear]
  change iSup law = _
  apply le_antisymm
  · apply iSup_le
    intro k
    cases k with
    | zero => rw [hz];exact bot_le
    | succ k => rw [hk];split <;> simp
  · calc _ = law (4+1) := by rw [hk];norm_num
         _ ≤ iSup law := le_iSup law _

private theorem supported_state {F : Type*} [Field F] [Fintype F] (k : ℕ) (s : FieldRAM.State F)
    (hs : s ∈ (RandomFieldRAM.run linearSampler (input F) k).support) :
    s.fieldOps=0 ∧ s.fieldSpace≤2 ∧ (5≤k → s.status=.done) ∧
      (s.status=.done → ∃ a : F, FieldRAM.readOutput s = linearOutput a) := by
  classical
  cases k with
  | zero =>
    simp [RandomFieldRAM.run] at hs
    subst s
    simp [FieldRAM.initial,input]
  | succ k =>
    rw [sampler_run,PMF.mem_support_map_iff] at hs
    obtain ⟨a,_,rfl⟩ := hs
    obtain ⟨_,hs,ho,hw,hout⟩ := tail_character a k
    refine ⟨ho,hw,fun h ↦ by simpa [show ¬k<4 by omega] using hs,?_⟩
    intro h
    have ht : 4≤k := by
      by_contra! ht
      simp [ht,h] at hs
    exact ⟨a,hout ht⟩
/-- The complete degree-one Las Vegas contract, counting the draw, with unit
expected cost and at most two field cells throughout every execution prefix. -/
theorem linearSampler_lasVegas (F : Type*) [Field F] [Fintype F] :
    CountedRandomFieldRAM.LasVegasWithin linearSampler (⟨[1,Fintype.card F],[]⟩ : FieldRAM.Input F)
      (fun out ↦ ∃ f : F[X], f.Monic ∧ Irreducible f ∧ f.natDegree=1 ∧
        canonicalPolynomialOutput out f) 1 2 := by
  classical
  let I := input F
  have total (k : ℕ) : RandomFieldRAM.doneProbability linearSampler I k ≤ 1 := by
    unfold RandomFieldRAM.doneProbability
    rw [← (RandomFieldRAM.run linearSampler I k).tsum_coe]
    gcongr with s
    split <;> simp
  have done : RandomFieldRAM.doneProbability linearSampler I 5 = 1 := by
    unfold RandomFieldRAM.doneProbability
    rw [← (RandomFieldRAM.run linearSampler I 5).tsum_coe]
    apply tsum_congr
    intro s
    by_cases hz : RandomFieldRAM.run linearSampler I 5 s = 0
    · simp [hz]
    · simp [(supported_state 5 s hz).2.2.1 (by rfl)]
  have arithmetic : RandomFieldRAM.expectedFieldOps linearSampler I = 0 := by
    unfold RandomFieldRAM.expectedFieldOps
    apply le_antisymm _ bot_le
    apply iSup_le
    intro k
    apply le_of_eq
    apply ENNReal.tsum_eq_zero.mpr
    intro s
    by_cases hz : RandomFieldRAM.run linearSampler I k s = 0
    · simp [hz]
    · simp [(supported_state k s hz).1]
  refine ⟨⟨le_antisymm (iSup_le total) (done ▸ le_iSup (RandomFieldRAM.doneProbability linearSampler I) 5),
    ?_, ?_, ?_⟩, (linearSampler_expectedOperations F).le⟩
  · intro k s hs hd
    obtain ⟨a,ho⟩ := (supported_state k s hs).2.2.2 hd
    refine ⟨X+C a,monic_X_add_C a,irreducible_of_degree_eq_one (degree_X_add_C a),
      natDegree_X_add_C a,?_⟩
    simp [canonicalPolynomialOutput,ho,linearOutput,linearCoefficients]
  · change RandomFieldRAM.expectedFieldOps linearSampler I ≤ 1
    rw [arithmetic]
    exact bot_le
  · intro k s hs
    exact (supported_state k s hs).2.1

end ANTLocal.Ch20.UniformLinear

namespace ANTLocal.Ch20.Proposal

open Polynomial

noncomputable def monicProposal {F : Type*} [Field F] {d : ℕ}
    (c : Fin d → F) : F[X] :=
  X ^ d + ∑ i : Fin d, monomial i.val (c i)

variable {F : Type*} [Field F] {d : ℕ}

theorem monicProposal_coeff_low (c : Fin d → F) {i : ℕ} (hi : i < d) :
    (monicProposal c).coeff i = c ⟨i, hi⟩ := by
  classical
  have hs :
      (∑ j : Fin d, (monomial j.val (c j) : F[X]).coeff i) =
        c ⟨i, hi⟩ := by
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin d)]
    · simp [Polynomial.coeff_monomial]
    · intro j _ hj
      have hv : j.val ≠ i := by
        intro hv
        exact hj (Fin.ext hv)
      simp [Polynomial.coeff_monomial, hv, Ne.symm hv]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  simpa [monicProposal, Polynomial.coeff_X_pow,
    ne_of_lt hi, ne_of_gt hi] using hs

private theorem tail_coeff_eq_zero (c : Fin d → F) {i : ℕ} (hi : d ≤ i) :
    (∑ j : Fin d, monomial j.val (c j) : F[X]).coeff i = 0 := by
  classical
  have hs :
      (∑ j : Fin d, (monomial j.val (c j) : F[X]).coeff i) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hj : j.val < i := lt_of_lt_of_le j.isLt hi
    simp [Polynomial.coeff_monomial, ne_of_lt hj, ne_of_gt hj]
  simpa using hs

theorem monicProposal_coeff_leading (c : Fin d → F) :
    (monicProposal c).coeff d = 1 := by
  classical
  rw [monicProposal, Polynomial.coeff_add, tail_coeff_eq_zero c (le_refl d)]
  simp [Polynomial.coeff_X_pow]

theorem monicProposal_injective :
    Function.Injective (monicProposal (F := F) (d := d)) := by
  intro c c' h
  funext i
  simpa only [monicProposal_coeff_low c i.isLt,
    monicProposal_coeff_low c' i.isLt] using
    congrArg (fun p : F[X] => p.coeff i.val) h

theorem monicProposal_natDegree (c : Fin d → F) :
    (monicProposal c).natDegree = d := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [monicProposal, Polynomial.coeff_add,
      tail_coeff_eq_zero c (Nat.le_of_lt hi)]
    simp [Polynomial.coeff_X_pow, ne_of_lt hi, ne_of_gt hi]
  · rw [monicProposal_coeff_leading]
    exact one_ne_zero

theorem monicProposal_monic (c : Fin d → F) :
    (monicProposal c).Monic := by
  change (monicProposal c).coeff (monicProposal c).natDegree = 1
  rw [monicProposal_natDegree, monicProposal_coeff_leading]

end ANTLocal.Ch20.Proposal

@[expose] public section

namespace ANTLocal.Ch20.Proposal
open Polynomial
open scoped ENNReal
variable {F : Type*} [Field F] {d : ℕ}

/-- The coefficient sampler enumerates every monic degree-d candidate exactly once. -/
noncomputable def monicProposalEquiv (F : Type*) [Field F] (d : ℕ) :
    (Fin d → F) ≃ {f : F[X] // f.Monic ∧ f.natDegree=d} where
  toFun c := ⟨monicProposal c,monicProposal_monic _,monicProposal_natDegree _⟩
  invFun f := fun i => f.val.coeff i.val
  left_inv c := by funext i;exact monicProposal_coeff_low c i.isLt
  right_inv f := by
    apply Subtype.ext
    ext i
    change (monicProposal (fun j : Fin d => f.val.coeff j.val)).coeff i=f.val.coeff i
    rcases lt_trichotomy i d with low|eq|high
    · exact monicProposal_coeff_low _ low
    · subst i;rw [monicProposal_coeff_leading];exact f.property.1.symm.trans (congrArg f.val.coeff f.property.2)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [monicProposal_natDegree]),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [f.property.2])]

/-- Independent uniform draws of the coefficients, in the same primitive law
as RandomFieldRAM's uniform instruction. Later draws are appended at larger coefficient indices. -/
noncomputable def drawCoefficients (F : Type*) [Field F] [Fintype F] : (d : ℕ) → PMF (Fin d → F)
  | 0 => PMF.pure (fun i => Fin.elim0 i)
  | d+1 => (drawCoefficients F d).bind fun c => (PMF.uniformOfFintype F).map fun x => Fin.snoc c x

private theorem snoc_eq_iff' {s : ℕ} (x : F) (c : Fin s → F) (v : Fin (s+1) → F) :
    v=Fin.snoc c x ↔ x=v (Fin.last s) ∧ c=Fin.init v := by
  constructor
  · intro eq
    symm at eq
    exact ⟨by simpa using congrFun eq (Fin.last s),by simpa using congrArg Fin.init eq⟩
  · rintro ⟨rfl,rfl⟩;exact (Fin.snoc_init_self _).symm

/-- The joint point mass is exactly q^(-d), including the empty vector. -/
theorem drawCoefficients_uniform (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    drawCoefficients F d=PMF.uniformOfFintype (Fin d → F) := by
  classical
  induction d with
  | zero =>
    ext f
    have eq : f=(fun i : Fin 0 => (Fin.elim0 i : F)) := funext (fun i => Fin.elim0 i)
    simp [drawCoefficients,PMF.pure_apply,eq,PMF.uniformOfFintype_apply]
  | succ d ih =>
    ext f
    rw [drawCoefficients,ih,PMF.bind_apply]
    have inner (c : Fin d → F) :
        ((PMF.uniformOfFintype F).map (fun x => Fin.snoc c x)) f =
          if c=Fin.init f then (Fintype.card F:ℝ≥0∞)⁻¹ else 0 := by
      rw [PMF.map_apply];by_cases eq : c=Fin.init f
      · simp [snoc_eq_iff',eq,PMF.uniformOfFintype_apply]
      · simp [snoc_eq_iff',eq]
    simp [inner,PMF.uniformOfFintype_apply,Finset.mul_sum, mul_ite, pow_succ, ENNReal.mul_inv]

open scoped Classical in
/-- A full monic candidate of any degree has the same exact probability as
each other candidate. All other polynomials have probability zero. -/
theorem monicProposal_draw_probability [Fintype F] (d : ℕ) (f : F[X]) :
    ((drawCoefficients F d).map monicProposal) f =
      if f.Monic ∧ f.natDegree=d then ((Fintype.card F:ℝ≥0∞)^d)⁻¹ else 0 := by
  classical
  rw [drawCoefficients_uniform]
  by_cases hg : f.Monic ∧ f.natDegree=d
  · rw [if_pos hg]
    let c := (monicProposalEquiv F d).symm ⟨f,hg⟩
    have eq : monicProposal c=f := congrArg Subtype.val ((monicProposalEquiv F d).apply_symm_apply ⟨f,hg⟩)
    rw [←eq,PMF.map_apply]
    simp [monicProposal_injective.eq_iff,PMF.uniformOfFintype_apply]
  · rw [if_neg hg,PMF.map_apply]
    have ne (c : Fin d → F) : monicProposal c≠f := fun h => hg (h ▸ ⟨monicProposal_monic c,monicProposal_natDegree c⟩)
    simp [fun c => Ne.symm (ne c)]

end ANTLocal.Ch20.Proposal

namespace ANTLocal.Ch20.Proposal
open Polynomial ANTLocal.Computation ANTLocal.Ch19
open scoped ENNReal

/-- One degree-independent program: sample the low coefficients, set the leading
cell to one, and return the resulting coefficient list. -/
def candidateSampler : RandomFieldRAM.Program :=
  [.deterministic (.natConst 3 1),.deterministic (.natConst 2 0),
   .deterministic (.branchNatLt 2 0 3 6),.uniform 2,
   .deterministic (.natAdd 2 2 3),.deterministic (.jump 2),
   .deterministic (.fieldConst 2 1),.deterministic (.natAdd 1 0 3),
   .deterministic (.natConst 0 0),.deterministic .halt]

private def coeffInput (F : Type*) [Fintype F] (d : ℕ) : FieldRAM.Input F := ⟨[d,Fintype.card F],[]⟩
private def controls (F : Type*) [Field F] [Fintype F] (d j : ℕ) : ℕ → ℕ :=
  Function.update (Function.update (FieldRAM.initial (coeffInput F d)).naturals 3 1) 2 j
private def fieldsOf {F : Type*} [Field F] {j : ℕ} (c : Fin j → F) (i : ℕ) :=
  if h : i < j then c ⟨i,h⟩ else 0
private def staged {F : Type*} [Field F] [Fintype F] (d j : ℕ) (c : Fin j → F) : FieldRAM.State F :=
  ⟨2,controls F d j,fieldsOf c,.running,0,j⟩
private def pending {F : Type*} [Field F] [Fintype F] (d j : ℕ) (c : Fin j → F) (x : F) : FieldRAM.State F :=
  FieldRAM.nextField {(staged d j c) with pc:=3} j x [] 0

private theorem fields_snoc {F : Type*} [Field F] {j : ℕ} (c : Fin j → F) (x : F) :
    Function.update (fieldsOf c) j x=fieldsOf (Fin.snoc c x) := by
  funext i
  rcases lt_trichotomy i j with lt|eq|gt
  · rw [Function.update_of_ne (by omega : i≠j)]
    simp only [fieldsOf,lt,dif_pos,show i<j+1 by omega]
    change c ⟨i,lt⟩=Fin.snoc (α:=fun _ : Fin (j+1) => F) c x (⟨i,lt⟩ : Fin j).castSucc
    exact (Fin.snoc_castSucc (α:=fun _ : Fin (j+1) => F) x c (⟨i,lt⟩ : Fin j)).symm
  · subst i
    rw [Function.update_self]
    change x=(if h : j<j+1 then Fin.snoc (α:=fun _ : Fin (j+1) => F) c x ⟨j,h⟩ else 0)
    rw [dif_pos (by omega)]
    exact (Fin.snoc_last (α:=fun _ : Fin (j+1) => F) (p:=c) (x:=x)).symm
  · simp [fieldsOf,Function.update_of_ne (by omega : i≠j),show ¬i<j by omega,show ¬i<j+1 by omega]

private theorem deterministic_move {F : Type*} [Field F] [Fintype F]
    {s : FieldRAM.State F} {n : ℕ} {op : FieldRAM.Instr} {b : FieldRAM.State F}
    (ok : s.status=.running) (fetch : candidateSampler[s.pc]?=some (.deterministic op))
    (action : FieldRAM.step (RandomFieldRAM.deterministicCode candidateSampler) s=b) :
    countedRandomStep candidateSampler (s,n)=PMF.pure (b,n) := by
  simp [countedRandomStep,RandomFieldRAM.step,ok,fetch,action,PMF.pure_map]

private theorem sample_cycle {F : Type*} [Field F] [Fintype F] (d j : ℕ) (c : Fin j → F)
    (guard : j<d) :
    (((countedRandomStep candidateSampler (staged d j c,j)).bind (countedRandomStep candidateSampler)).bind
      (countedRandomStep candidateSampler)).bind (countedRandomStep candidateSampler) =
      (PMF.uniformOfFintype F).map (fun x => (staged d (j+1) (Fin.snoc c x),j+1)) := by
  let a := {(staged d j c) with pc:=3}
  let b (x : F) := pending d j c x
  let e (x : F) := {(staged d (j+1) (Fin.snoc c x)) with pc:=5}
  have enter : countedRandomStep candidateSampler (staged d j c,j)=PMF.pure (a,j) := by
    apply deterministic_move rfl (op:=.branchNatLt 2 0 3 6) (by rfl)
    simp [FieldRAM.step,staged,controls,RandomFieldRAM.deterministicCode,candidateSampler,
      FieldRAM.initial,coeffInput,a,guard]
  have pick : countedRandomStep candidateSampler (a,j)=(PMF.uniformOfFintype F).map (fun x=>(b x,j+1)) := by
    simp [countedRandomStep,RandomFieldRAM.step,a,b,pending,candidateSampler,staged,controls,
      PMF.map_comp,Function.comp_def]
  have inc (x : F) : countedRandomStep candidateSampler (b x,j+1)=PMF.pure (e x,j+1) := by
    apply deterministic_move rfl (op:=.natAdd 2 2 3) (by rfl)
    simp [b,pending,FieldRAM.step,staged,FieldRAM.nextField,FieldRAM.nextNat,FieldRAM.touch,controls,
      candidateSampler,RandomFieldRAM.deterministicCode,fields_snoc,e]
  have jmp (x : F) : countedRandomStep candidateSampler (e x,j+1)=PMF.pure (staged d (j+1) (Fin.snoc c x),j+1) := by
    apply deterministic_move rfl (op:=.jump 2) (by rfl)
    simp [e,staged,candidateSampler,RandomFieldRAM.deterministicCode,FieldRAM.step]
  rw [enter,PMF.pure_bind,pick,PMF.bind_map]
  have k : countedRandomStep candidateSampler ∘ (fun x => (b x,j+1))=PMF.pure ∘ (fun x => (e x,j+1)) :=
    funext inc
  rw [k,PMF.bind_pure_comp,PMF.bind_map]
  have k' : countedRandomStep candidateSampler ∘ (fun x => (e x,j+1)) =
      PMF.pure ∘ (fun x => (staged d (j+1) (Fin.snoc c x),j+1)) := funext jmp
  rw [k',PMF.bind_pure_comp]

private theorem staged_law (F : Type*) [Field F] [Fintype F] (d j : ℕ) (hj : j≤d) :
    countedRandomRun candidateSampler (coeffInput F d) (2+4*j)=
      (drawCoefficients F j).map (fun c => (staged d j c,j)) := by
  induction j with
  | zero =>
    have empty : fieldsOf (fun i : Fin 0 => (Fin.elim0 i : F))=(fun _ => 0) := by funext i;simp [fieldsOf]
    simp [drawCoefficients,countedRandomRun,countedRandomStep,RandomFieldRAM.step,FieldRAM.step,
      RandomFieldRAM.deterministicCode,candidateSampler,FieldRAM.initial,FieldRAM.nextNat,
      staged,controls,coeffInput,empty,PMF.pure_map]
  | succ j ih =>
    have g : j<d := by omega
    rw [show 2+4*(j+1)=(2+4*j)+1+1+1+1 by omega,countedRandomRun,countedRandomRun,countedRandomRun,countedRandomRun,
      ih (by omega),drawCoefficients]
    rw [PMF.bind_map,PMF.bind_bind,PMF.bind_bind,PMF.bind_bind,PMF.map_bind]
    congr 1
    funext c
    simpa [Function.comp_def,PMF.bind_bind,PMF.map_comp] using sample_cycle d j c g

end ANTLocal.Ch20.Proposal

namespace ANTLocal.Ch20.Proposal
open Polynomial ANTLocal.Computation ANTLocal.Ch19
open scoped ENNReal

private def finished {F : Type*} [Field F] [Fintype F] (d : ℕ) (c : Fin d → F) : FieldRAM.State F :=
  ⟨9,Function.update (Function.update (controls F d d) 1 (d+1)) 0 0,
    Function.update (fieldsOf c) d 1,.done,0,d+1⟩

private theorem finish_state {F : Type*} [Field F] [Fintype F] (d : ℕ) (c : Fin d → F) :
    ((((countedRandomStep candidateSampler (staged d d c,d)).bind (countedRandomStep candidateSampler)).bind
      (countedRandomStep candidateSampler)).bind (countedRandomStep candidateSampler)).bind
      (countedRandomStep candidateSampler)=PMF.pure (finished d c,d) := by
  simp [countedRandomStep,RandomFieldRAM.step,FieldRAM.step,candidateSampler,RandomFieldRAM.deterministicCode,
    staged,controls,FieldRAM.nextField,FieldRAM.nextNat,FieldRAM.touch,FieldRAM.initial,coeffInput,finished,
    PMF.pure_map]

private theorem read_finished {F : Type*} [Field F] [Fintype F] (d : ℕ) (c : Fin d → F) :
    FieldRAM.readOutput (finished d c)=⟨[],polynomialCoefficients (monicProposal c)⟩ := by
  have n : (finished d c).naturals 0=0 := by simp [finished]
  have f : (finished d c).naturals 1=d+1 := by simp [finished,Function.update_apply]
  unfold FieldRAM.readOutput polynomialCoefficients
  rw [n,f]
  simp only [List.ofFn_zero,FieldRAM.Output.mk.injEq,true_and]
  rw [monicProposal_natDegree]
  congr 1
  funext i
  change Function.update (fieldsOf c) d 1 i.val=(monicProposal c).coeff i.val
  by_cases small : i.val<d
  · rw [Function.update_of_ne (by omega : i.val≠d),monicProposal_coeff_low c small]
    simp [fieldsOf,small]
  · have eq : i.val=d := by omega
    rw [eq,Function.update_self,monicProposal_coeff_leading]

private theorem finishes (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    countedRandomRun candidateSampler (coeffInput F d) (4*d+7) =
      (drawCoefficients F d).map (fun c => (finished d c,d)) := by
  rw [show 4*d+7=(2+4*d)+1+1+1+1+1 by omega,
    countedRandomRun,countedRandomRun,countedRandomRun,countedRandomRun,countedRandomRun,
    staged_law F d d le_rfl]
  rw [PMF.bind_map,PMF.bind_bind,PMF.bind_bind,PMF.bind_bind,PMF.bind_bind]
  change (drawCoefficients F d).bind _ = _
  rw [← PMF.bind_pure_comp]
  congr 1
  funext c
  simpa [Function.comp_def,PMF.bind_bind] using finish_state d c

/-- For every degree and every finite field, the single concrete program
finishes after 4d+7 instruction ticks, using exactly d independent draws
and no field-arithmetic operations, and returns the dense monic proposal. -/
theorem candidateSampler_output_law (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    (countedRandomRun candidateSampler (⟨[d,Fintype.card F],[]⟩ : FieldRAM.Input F) (4*d+7)).map
      (fun z => (z.1.status,FieldRAM.readOutput z.1,z.1.fieldOps,z.2)) =
      (PMF.uniformOfFintype (Fin d → F)).map (fun c =>
        (FieldRAM.Status.done,(⟨[],polynomialCoefficients (monicProposal c)⟩ : FieldRAM.Output F),0,d)) := by
  change ((countedRandomRun candidateSampler (coeffInput F d) _).map _)=_
  rw [finishes,PMF.map_comp,drawCoefficients_uniform]
  congr 1
  funext c
  change (FieldRAM.Status.done,FieldRAM.readOutput (finished d c),0,d)=_
  rw [read_finished]

end ANTLocal.Ch20.Proposal

namespace ANTLocal.Ch20.Proposal
open Polynomial ANTLocal.Computation ANTLocal.Ch19
open scoped ENNReal
private theorem decode_proposal {R : Type*} [Semiring R] (p : R[X]) :
    polynomialOfList (polynomialCoefficients p) = p := by
  classical
  ext i
  have hlen : (polynomialCoefficients p).length = p.natDegree + 1 := by
    simp [polynomialCoefficients]
  rw [polynomialOfList, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, hlen]
  split_ifs with hi
  · rw [List.getElem?_eq_getElem (by rwa [hlen])]
    simp only [polynomialCoefficients, List.getElem_ofFn]
    rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm


open scoped Classical in
/-- Pointwise distribution of the polynomial decoded from the actual completed
field-machine output, for arbitrary degree and any candidate polynomial. -/
theorem candidateSampler_polynomial_probability {F : Type*} [Field F] [Fintype F] (d : ℕ) (f : F[X]) :
    ((countedRandomRun candidateSampler (⟨[d,Fintype.card F],[]⟩ : FieldRAM.Input F) (4*d+7)).map
      (fun s => polynomialOfList (FieldRAM.readOutput s.1).fields)) f =
      if f.Monic ∧ f.natDegree=d then ((Fintype.card F:ℝ≥0∞)^d)⁻¹ else 0 := by
  classical
  have law : (countedRandomRun candidateSampler (coeffInput F d) (4*d+7)).map
      (fun s => polynomialOfList (FieldRAM.readOutput s.1).fields) =
      (drawCoefficients F d).map monicProposal := by
    rw [finishes,PMF.map_comp]
    congr 1
    funext c
    change polynomialOfList (FieldRAM.readOutput (finished d c)).fields=monicProposal c
    rw [read_finished]
    exact decode_proposal _
  exact (congrFun (congrArg DFunLike.coe law) f).trans (monicProposal_draw_probability d f)

end ANTLocal.Ch20.Proposal

namespace ANTLocal.Ch20.Proposal
open Polynomial ANTLocal.Computation ANTLocal.Ch19
open scoped ENNReal

private noncomputable def coeffEquiv (F : Type*) [Field F] (d : ℕ) :
    (Fin d → F) ≃ MonicDegreeEq F d where
  toFun c := MonicDegreeEq.mk _ (monicProposal_monic c) (monicProposal_natDegree c)
  invFun f := (monicProposalEquiv F d).symm ⟨f.val,f.monic,f.natDegree⟩
  left_inv c := (monicProposalEquiv F d).symm_apply_apply c
  right_inv f := by
    apply Subtype.ext
    exact congrArg (fun z : {g : F[X] // g.Monic ∧ g.natDegree=d} => z.val)
      ((monicProposalEquiv F d).apply_symm_apply ⟨f.val,f.monic,f.natDegree⟩)

private noncomputable def allowedEquiv (F : Type*) [Field F] (d : ℕ) :
    {c : Fin d → F // Irreducible (monicProposal c)} ≃
      {p : MonicDegreeEq F d // Irreducible p.val} :=
  (coeffEquiv F d).subtypeEquiv (fun _=>Iff.rfl)

/-- The truth value obtained by testing the decoded output of an actual completed
proposal. Only the truth value is used here; no cost is assigned to a test. -/
noncomputable def candidateAcceptance (F : Type*) [Field F] [Fintype F] (d : ℕ) : PMF Bool := by
  classical
  exact (countedRandomRun candidateSampler (⟨[d,Fintype.card F],[]⟩ : FieldRAM.Input F) (4*d+7)).map
    (fun s => decide (Irreducible (polynomialOfList (FieldRAM.readOutput s.1).fields)))

/-- Exact one-trial hit and rejection masses for the generated monic word, using
the source's irreducible count rather than a probability parameter. -/
theorem candidateAcceptance_masses (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    let h : ℝ≥0∞ := (Polynomial.numberOfMonicIrreducibles F d:ℝ≥0∞) / (Fintype.card F:ℝ≥0∞)^d
    candidateAcceptance F d true=h ∧ candidateAcceptance F d false=1-h := by
  classical
  have flag : candidateAcceptance F d = (PMF.uniformOfFintype (Fin d → F)).map
      (fun c => decide (Irreducible (monicProposal c))) := by
    change (countedRandomRun candidateSampler (coeffInput F d) (4*d+7)).map _=_
    rw [finishes,PMF.map_comp,drawCoefficients_uniform]
    congr 1
    funext c
    change decide (Irreducible (polynomialOfList (FieldRAM.readOutput (finished d c)).fields))=_
    rw [read_finished];simp only [decode_proposal]
  let good : Set (Fin d → F) := {c | Irreducible (monicProposal c)}
  have cardinal : Fintype.card good=Polynomial.numberOfMonicIrreducibles F d := by
    change Fintype.card good=Nat.card {p : MonicDegreeEq F d // Irreducible p.val}
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (allowedEquiv F d)
  have accept : candidateAcceptance F d true=(Polynomial.numberOfMonicIrreducibles F d:ℝ≥0∞) /
        (Fintype.card F:ℝ≥0∞)^d := by
    rw [flag,←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    have events : (fun c : Fin d → F => decide (Irreducible (monicProposal c))) ⁻¹' {true} = good := by
      ext c;simp [good]
    rw [events,PMF.toOuterMeasure_uniformOfFintype_apply,cardinal]
    simp
  refine ⟨accept,?_⟩
  have total := (candidateAcceptance F d).tsum_coe
  rw [tsum_fintype,Fintype.sum_bool] at total
  rw [←accept,←total]
  simp [(candidateAcceptance F d).apply_ne_top]

/-- Probability law for surviving n fresh trials. A true value means that
every tested candidate so far was reducible. -/
noncomputable def missedTrials (F : Type*) [Field F] [Fintype F] (d : ℕ) : ℕ → PMF Bool
  | 0 => PMF.pure true
  | n+1 => (missedTrials F d n).bind (fun missed =>
      if missed then (candidateAcceptance F d).map (!·) else PMF.pure false)

theorem missedTrials_probability (F : Type*) [Field F] [Fintype F] (d n : ℕ) :
    missedTrials F d n true=(candidateAcceptance F d false)^n := by
  induction n with
  | zero => simp [missedTrials,PMF.pure_apply]
  | succ n ih =>
    rw [missedTrials,PMF.bind_apply,tsum_fintype,Fintype.sum_bool,pow_succ,←ih]
    simp [PMF.map_apply,PMF.pure_apply,tsum_fintype,Fintype.sum_bool]

/-- Summing the survival probabilities gives the exact expected number of
proposals until the first irreducible. The bound 2d invokes the verified finite-
field counting inequality from Chapter 19. -/
theorem expected_proposals_eq_and_le (F : Type*) [Field F] [Fintype F] (d : ℕ) (hd : 1≤d) :
    let mean := ∑' n, missedTrials F d n true
    mean=(Fintype.card F:ℝ≥0∞)^d / Polynomial.numberOfMonicIrreducibles F d ∧ mean≤2*d := by
  let q := Fintype.card F
  let I := Polynomial.numberOfMonicIrreducibles F d
  have count : q^d≤2*d*I := _root_.Ch19.pow_le_two_mul_mul_numberOfMonicIrreducibles F d hd
  have positive : 0<I := by
    by_contra! bad
    have iz : I=0 := by omega
    rw [iz,mul_zero] at count
    exact (Nat.not_lt_of_ge count) (pow_pos (show 0<q from Fintype.card_pos) d)
  have nozero : (I:ℝ≥0∞)≠0 := by exact_mod_cast positive.ne'
  obtain ⟨yes,no⟩ := candidateAcceptance_masses F d
  have capped := (candidateAcceptance F d).coe_le_one true
  have mean : (∑' n, missedTrials F d n true)=(q:ℝ≥0∞)^d/(I:ℝ≥0∞) := by
    simp only [missedTrials_probability]
    rw [ENNReal.tsum_geometric,no,←yes,ENNReal.sub_sub_cancel ENNReal.one_ne_top capped,yes]
    exact ENNReal.inv_div (by left;finiteness) (by right;exact nozero)
  refine ⟨mean,?_⟩
  change (∑' n, missedTrials F d n true)≤(2:ℝ≥0∞)*d
  rw [mean]
  apply (ENNReal.div_le_iff_le_mul (.inl nozero) (.inl (by finiteness))).mpr
  exact_mod_cast count

end ANTLocal.Ch20.Proposal

namespace ANTLocal.Ch20.Proposal
open Polynomial ANTLocal.Computation ANTLocal.Ch19
open scoped ENNReal

/-- One more independently generated candidate, after n prior tested draws.
A value is returned precisely when this draw is the first irreducible. -/
noncomputable def firstHitAt (F : Type*) [Field F] [Fintype F] (d n : ℕ) : PMF (Option F[X]) := by
  classical
  let trial := (countedRandomRun candidateSampler (⟨[d,Fintype.card F],[]⟩ : FieldRAM.Input F) (4*d+7)).map
    (fun s => polynomialOfList (FieldRAM.readOutput s.1).fields)
  exact (missedTrials F d n).bind (fun earlierMissed =>
    if earlierMissed then trial.map (fun f => if Irreducible f then some f else none) else PMF.pure none)

open scoped Classical in
/-- The value distribution of the first irreducible among the independent
physical proposals. Summing over all possible first-acceptance rounds recovers
the source's uniform law on every monic irreducible of prescribed degree. -/
theorem first_irreducible_output {F : Type*} [Field F] [Fintype F] (d : ℕ) (hd : 1≤d) (f : F[X]) :
    (∑' n, firstHitAt F d n (some f)) =
      if f.Monic ∧ Irreducible f ∧ f.natDegree=d then 1/(Polynomial.numberOfMonicIrreducibles F d:ℝ≥0∞) else 0 := by
  classical
  let trial := (countedRandomRun candidateSampler (⟨[d,Fintype.card F],[]⟩ : FieldRAM.Input F) (4*d+7)).map
    (fun s => polynomialOfList (FieldRAM.readOutput s.1).fields)
  have point (n : ℕ) : firstHitAt F d n (some f) =
      missedTrials F d n true * (if Irreducible f then trial f else 0) := by
    have flag (g : F[X]) : (some f=(if Irreducible g then some g else none)) ↔ g=f ∧ Irreducible f := by
      by_cases ir : Irreducible g <;> by_cases eq : g=f <;> simp_all [eq_comm]
    rw [firstHitAt,PMF.bind_apply,tsum_fintype,Fintype.sum_bool]
    by_cases ir : Irreducible f
    · simp [PMF.pure_apply,PMF.map_apply,flag,ir,trial]
    · simp [PMF.pure_apply,PMF.map_apply,flag,ir]
  simp only [point,ENNReal.tsum_mul_right]
  rw [(expected_proposals_eq_and_le F d hd).1]
  have cmp : trial f=if f.Monic ∧ f.natDegree=d then ((Fintype.card F:ℝ≥0∞)^d)⁻¹ else 0 :=
    candidateSampler_polynomial_probability d f
  rw [cmp]
  by_cases mon : f.Monic <;> by_cases ir : Irreducible f <;> by_cases deg : f.natDegree=d <;> simp [mon,ir,deg]
  let Q : ℝ≥0∞ := (Fintype.card F:ℝ≥0∞)^d
  have side : Q≠0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  have finite : Q≠⊤ := by dsimp [Q];finiteness
  change (Q/_) * Q⁻¹=_
  rw [div_eq_mul_inv,mul_right_comm,ENNReal.mul_inv_cancel side finite,one_mul]

end ANTLocal.Ch20.Proposal

end

@[expose] public section
namespace ANTLocal.Ch20.Proposal
open Polynomial ANTLocal.Computation ANTLocal.Ch19
open scoped ENNReal

/-- One physical candidate draw followed by the polynomial-algebra IPT loop:
the loop computes successive Frobenius residues and inspects the degrees of
their gcds. A rejected proposal returns no polynomial. -/
noncomputable def iptRound (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :
    PMF (Option F[X]) :=
  (countedRandomRun candidateSampler (⟨[d,Fintype.card F],[]⟩ : FieldRAM.Input F) (4*d+7)).map
    (fun s =>
      let f := polynomialOfList (FieldRAM.readOutput s.1).fields
      if iptAlgebraVerdict f then some f else none)

open scoped Classical in
private theorem ipt_round_filter (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (hd : 0 < d) :
    iptRound F d = (countedRandomRun candidateSampler (coeffInput F d) (4*d+7)).map
      (fun s =>
        let f := polynomialOfList (FieldRAM.readOutput s.1).fields
        if Irreducible f then some f else none) := by
  classical
  change (countedRandomRun candidateSampler (coeffInput F d) (4*d+7)).map _=_
  rw [finishes, PMF.map_comp, PMF.map_comp]
  congr 1
  funext c
  change
    (if iptAlgebraVerdict (polynomialOfList (FieldRAM.readOutput (finished d c)).fields) then
      some (polynomialOfList (FieldRAM.readOutput (finished d c)).fields) else none) = _
  rw [read_finished]
  simp only [Function.comp_apply, read_finished, decode_proposal]
  have eq := iptAlgebraVerdict_eq_true_iff (monicProposal_monic c)
    (show 0 < (monicProposal c).natDegree from (monicProposal_natDegree c).symm ▸ hd)
  simp only [eq]

/-- Repeating the IPT test on independent physical candidate draws only
while the previous tests have all returned rejection. -/
noncomputable def iptMissed (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :
    ℕ → PMF Bool
  | 0 => PMF.pure true
  | n + 1 => (iptMissed F d n).bind
      (fun missed => if missed then (iptRound F d).map Option.isNone else PMF.pure false)

private theorem ipt_missed_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ)
    (hd : 1 ≤ d) (n : ℕ) : iptMissed F d n = missedTrials F d n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iptMissed, missedTrials, ih]
    congr 1
    funext b
    cases b
    · rfl
    · simp only [if_true, Bool.true_eq]
      rw [ipt_round_filter F d hd, candidateAcceptance, PMF.map_comp, PMF.map_comp]
      congr 1
      funext x
      dsimp [Function.comp_def]
      split <;> simp_all

/-- For the mathematical IPT loop on the actual sampled output, the exact
expected number of trials is the reciprocal of the irreducible density. -/
theorem ipt_expected_trials (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ)
    (hd : 1 ≤ d) :
    (∑' n, iptMissed F d n true) = (Fintype.card F : ℝ≥0∞)^d /
      Polynomial.numberOfMonicIrreducibles F d ∧ (∑' n, iptMissed F d n true) ≤ 2 * d := by
  simp only [ipt_missed_eq F d hd]
  exact expected_proposals_eq_and_le F d hd

open scoped Classical in
/-- The accepted output of the actual coefficient sampler followed by the
Frobenius/gcd IPT loop has equal mass on every monic irreducible of degree d. -/
theorem ipt_first_output {F : Type*} [Field F] [Fintype F] [DecidableEq F] (d : ℕ)
    (hd : 1 ≤ d) (f : F[X]) :
    (∑' n, ((iptMissed F d n).bind (fun b =>
      if b then iptRound F d else PMF.pure none)) (some f)) =
      if f.Monic ∧ Irreducible f ∧ f.natDegree = d then
        1 / (Polynomial.numberOfMonicIrreducibles F d : ℝ≥0∞) else 0 := by
  classical
  refine Eq.trans (b := ∑' n, firstHitAt F d n (some f)) ?_ ?_
  swap
  · by_cases good : f.Monic ∧ Irreducible f ∧ f.natDegree = d
    · simpa only [if_pos good] using first_irreducible_output d hd f
    · simpa only [if_neg good] using first_irreducible_output d hd f
  apply tsum_congr
  intro n
  rw [ipt_missed_eq F d hd, ipt_round_filter F d hd, firstHitAt]
  congr 2
  funext b
  cases b
  · rfl
  · simp only [if_true, Bool.true_eq, PMF.map_comp, Function.comp_def]
    rfl

end ANTLocal.Ch20.Proposal

end

@[expose] public section
namespace ANTLocal.Ch20.Proposal

open Polynomial ANTLocal.Computation ANTLocal.Ch19

/-- Continue the counted random machine from the state and draw count produced
by the preceding part of a trial. -/
noncomputable def continueCountedKernel {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (fuel : ℕ) (state : FieldRAM.State F × ℕ) :
    PMF (FieldRAM.State F × ℕ) :=
  (fun (p : PMF (FieldRAM.State F × ℕ)) => p.bind (countedRandomStep code))^[fuel]
    (PMF.pure state)

private theorem countedStep_no_draw {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s : FieldRAM.State F) (draws : ℕ)
    (h : ∀ a, code[s.pc]? ≠ some (.uniform a)) :
    countedRandomStep code (s, draws) =
      PMF.pure (FieldRAM.step (RandomFieldRAM.deterministicCode code) s, draws) := by
  by_cases r : s.status = .running
  · cases fetch : code[s.pc]? with
    | none => simp [countedRandomStep, RandomFieldRAM.step, r, fetch, PMF.pure_map]
    | some op =>
      cases op with
      | deterministic i => simp [countedRandomStep, RandomFieldRAM.step, r, fetch, PMF.pure_map]
      | uniform i => exact (h i fetch).elim
  · simp [countedRandomStep, RandomFieldRAM.step, FieldRAM.step, r, PMF.pure_map]

/-- A deterministic segment in a random trial has its actual FieldRAM state
and arithmetic charges, preserving the number of preceding random draws. -/
theorem continueCountedKernel_eq_run {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (input : FieldRAM.Input F) (time draws fuel : ℕ)
    (h : ∀ k < fuel, ∀ a,
      code[(FieldRAM.run (RandomFieldRAM.deterministicCode code) input (time+k)).pc]?
        ≠ some (.uniform a)) :
    continueCountedKernel code fuel
      (FieldRAM.run (RandomFieldRAM.deterministicCode code) input time, draws) =
    PMF.pure (FieldRAM.run (RandomFieldRAM.deterministicCode code) input (time+fuel), draws) := by
  induction fuel with
  | zero => simp [continueCountedKernel]
  | succ fuel ih =>
    have prior := ih (fun k hk => h k (by omega))
    unfold continueCountedKernel at prior ⊢
    rw [Function.iterate_succ_apply', prior, PMF.pure_bind]
    rw [show time+fuel.succ=time+fuel+1 by omega, FieldRAM.run]
    exact countedStep_no_draw code _ draws (h fuel (Nat.lt_succ_self fuel))

/-- The monic remainder phase used by the irreducibility test can execute
inside a counted random trial. Its resulting coefficient vector and total
field-operation count are exact, including the cost of earlier random draws. -/
theorem countedMonicReduction_correct {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (input : FieldRAM.Input F)
    (time draws entry d B U w T S : ℕ) (a b : F[X])
    (fetch : ∀ j < 20, (RandomFieldRAM.deterministicCode code)[entry+j]? =
      (FrobeniusMachine.monicReductionCode entry)[j]?)
    (pc : (FieldRAM.run (RandomFieldRAM.deterministicCode code) input time).pc = entry)
    (running : (FieldRAM.run (RandomFieldRAM.deterministicCode code) input time).status = .running)
    (regs : let s := FieldRAM.run (RandomFieldRAM.deterministicCode code) input time
      s.naturals 8 = d ∧ s.naturals 9 = B ∧ s.naturals 10 = U ∧ s.naturals 11 = w ∧
        s.naturals 5 = T ∧ s.naturals 12 = S)
    (hb : b.Monic) (db : b.natDegree = d) (wa : a.degree < (w : ℕ)) (dw : d ≤ w)
    (hB : B+d+1 ≤ U) (hT : U+w ≤ T) (hS : U+w ≤ S) (sep : T ≠ S)
    (coeffA : ∀ k < w, (FieldRAM.run (RandomFieldRAM.deterministicCode code) input time).fields (U+k) = a.coeff k)
    (coeffB : ∀ k < d, (FieldRAM.run (RandomFieldRAM.deterministicCode code) input time).fields (B+k) = b.coeff k)
    (noDraw : ∀ k < 3+(w-d)*(11+7*d)+1, ∀ addr,
      code[(FieldRAM.run (RandomFieldRAM.deterministicCode code) input (time+k)).pc]?
        ≠ some (.uniform addr)) :
    let s := FieldRAM.run (RandomFieldRAM.deterministicCode code) input time
    (continueCountedKernel code (3+(w-d)*(11+7*d)+1) (s, draws)).map
      (fun z => ((fun k : Fin w => z.1.fields (U+k.val)), totalFieldOperations z)) =
    PMF.pure ((fun k : Fin w => (a %ₘ b).coeff k.val), s.fieldOps + draws + 2*d*(w-d)) := by
  obtain ⟨h8,h9,h10,h11,h5,h12⟩ := regs
  obtain ⟨_,_,op,_,out,_,_⟩ := FrobeniusMachine.monicReduction_correct
    (RandomFieldRAM.deterministicCode code) input time entry d B U w T S a b fetch pc running
    h8 h9 h10 h11 h5 h12 hb db wa dw hB hT hS sep coeffA coeffB
  dsimp only
  rw [continueCountedKernel_eq_run code input time draws _ noDraw, PMF.pure_map]
  simp only [totalFieldOperations]
  have time_eq :
      time+(3+(w-d)*(11+7*d)+1) = time+3+(w-d)*(11+7*d)+1 := by omega
  rw [time_eq, op]
  exact congrArg PMF.pure (Prod.ext (funext fun k => out k.val k.isLt) (by omega))

end ANTLocal.Ch20.Proposal
end

@[expose] public section
namespace ANTLocal.Ch20.Proposal

open Polynomial ANTLocal.Computation ANTLocal.Ch19

/-- Regard an executable field program as a draw-free random field program. -/
def liftFieldProgram (code : FieldRAM.Program) : RandomFieldRAM.Program :=
  code.map RandomFieldRAM.Instr.deterministic

private theorem deterministicCode_lift (code : FieldRAM.Program) :
    RandomFieldRAM.deterministicCode (liftFieldProgram code) = code := by
  induction code with
  | nil => rfl
  | cons op tail ih =>
    change op :: RandomFieldRAM.deterministicCode (liftFieldProgram tail) = op :: tail
    rw [ih]

private theorem liftFieldProgram_noUniform (code : FieldRAM.Program) (i a : ℕ) :
    (liftFieldProgram code)[i]? ≠ some (.uniform a) := by
  simp only [liftFieldProgram,List.getElem?_map]
  cases code[i]? <;> simp

/-- A lifted segment has the same actual state as the deterministic run and
keeps any earlier random draws in the total charge. -/
theorem continueLiftedFieldProgram_eq_run {F : Type*} [Field F] [Fintype F]
    (code : FieldRAM.Program) (input : FieldRAM.Input F) (time fuel draws : ℕ) :
    continueCountedKernel (liftFieldProgram code) fuel (FieldRAM.run code input time, draws) =
      PMF.pure (FieldRAM.run code input (time+fuel), draws) := by
  have lift := continueCountedKernel_eq_run (liftFieldProgram code) input time draws fuel
    (fun k hk a => liftFieldProgram_noUniform code _ a)
  simpa only [deterministicCode_lift] using lift

open ANTLocal.Computation.FieldRAM in
open ANTLocal.Ch20.FrobeniusMachine.IPTInput in
open ANTLocal.Ch20.FrobeniusMachine.IPTOuter in
open ANTLocal.Ch20.FrobeniusMachine.OuterEntry in
set_option maxHeartbeats 2600000 in
-- Check the exact fixed code without reducing the startup and loop traces.
private theorem physicalIptExplicit {F : Type*} [Field F] [Fintype F] (f : F[X])
    (hf : f.Monic) (hd : 0 < f.natDegree) :
    ∃ out : FieldRAM.Output F, out.fields=[] ∧
      ((out.naturals=[1] ∧ Irreducible f) ∨ (out.naturals=[0] ∧ ¬ Irreducible f)) ∧
      FieldRAM.ComputesWithWorkspace (fullCode (outerBodyCode 32))
        (polynomialInput [Fintype.card F] [f]) out
        (25*f.natDegree^3*Nat.size (Fintype.card F)) (25*(f.natDegree+1)^2) := by
  let body := outerBodyCode 32
  let code := fullCode body
  have prefixLength : entryPrefix.length = 32 := entryPrefix_length
  have placed : ∀ j < 311, code[32+j]? = (outerBodyCode 32)[j]? := by
    intro j _
    change (entryPrefix ++ body)[32+j]? = body[j]?
    have room : entryPrefix.length ≤ 32 + j := by rw [prefixLength];omega
    rw [List.getElem?_append_right room, prefixLength, Nat.add_sub_cancel_left]
  have finishGet : ∀ j < 4, code[339+j]? = finishCode[j]? := by
    intro j hj
    have slot : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases slot with rfl|rfl|rfl|rfl <;> rfl
  classical
  let d := f.natDegree
  let q := Fintype.card F
  have hq : 0 < q := Fintype.card_pos
  by_cases linear : f.natDegree = 1
  · obtain ⟨prime, ran⟩ := startupLinear f q body hf linear hq finishGet
    exact physicalIpt_linear_book code f linear prime ran
  · have large : 2 ≤ d := by dsimp [d]; omega
    obtain ⟨t, ht⟩ : ∃ t, startupFuel q = t := ⟨_, rfl⟩
    let input := polynomialInput [q] [f]
    let u := iptFrobeniusResidue q f 0
    have entered := startupPower f q body hf large hq
    rw [ht] at entered
    obtain ⟨pc, live, regs, banks, remaining, saved, small, free, cap⟩ := entered
    have ready : OuterReady (run code input t) 32 d q (d/2) f u :=
      ⟨pc, live, regs, banks, remaining, saved, small⟩
    have count : 0 < d/2 := by omega
    obtain ⟨fuel, done, out, ops, space⟩ :=
      outerBody_correct code input t 32 d q (d/2) f u large rfl hf hq count le_rfl placed ready
    have correct : IPTAssembly.earlyLoop q f (d/2) u = true ↔ Irreducible f :=
      IPTAssembly.earlyVerdict_eq_true_iff hf hd
    have charged : (run code input (t+fuel)).fieldOps ≤ (d/2)*IPTCost.testBudget d q := by
      have eq : (run code input t).fieldOps = 0 := free
      simpa only [eq, Nat.zero_add] using ops
    have fullSpace : (run code input (t+fuel)).fieldSpace ≤ 11*d+3 :=
      space.trans (max_le (cap.trans (show 3*d+2 ≤ 11*d+3 by omega)) le_rfl)
    exact physicalIpt_trace_book code f hd (t+fuel) _ correct done out charged fullSpace


/-- The actual IPT executable can be run as the deterministic part of a
counted trial. It starts on the dense serialization of the sampled
polynomial and carries the already incurred random draws through to its
verified verdict, without an additional random draw. -/
theorem countedIrreducibilityTest_correct {F : Type*} [Field F] [Fintype F]
    (f : F[X]) (mf : f.Monic) (hd : 0<f.natDegree) (draws : ℕ) :
    let code := FrobeniusMachine.OuterEntry.fullCode (FrobeniusMachine.IPTOuter.outerBodyCode 32)
    ∃ (fuel : ℕ) (b : Bool),
        let input := polynomialInput [Fintype.card F] [f]
        let z := FieldRAM.run code input fuel
        continueCountedKernel (liftFieldProgram code) fuel (FieldRAM.initial input, draws)
          = PMF.pure (z, draws) ∧
        z.status = .done ∧ FieldRAM.readOutput z = ⟨[b.toNat], []⟩ ∧
        (b = true ↔ Irreducible f) ∧
        totalFieldOperations (z,draws) ≤ draws+25*f.natDegree^3*Nat.size (Fintype.card F) ∧
        z.fieldSpace ≤ input.fields.length+25*(f.natDegree+1)^2 := by
  let code := FrobeniusMachine.OuterEntry.fullCode (FrobeniusMachine.IPTOuter.outerBodyCode 32)
  obtain ⟨out,empty,accepted,fuel,ops,space,actual,opBound,spaceBound⟩ := physicalIptExplicit f mf hd
  let input := polynomialInput [Fintype.card F] [f]
  have lifted := continueLiftedFieldProgram_eq_run code input 0 fuel draws
  simp only [FieldRAM.run,Nat.zero_add] at lifted
  obtain ⟨done,outEq,opEq,spaceEq⟩ := actual
  have charges : totalFieldOperations (FieldRAM.run code input fuel, draws) ≤
      draws+25*f.natDegree^3*Nat.size (Fintype.card F) := by
    change (FieldRAM.run code input fuel).fieldOps+draws ≤ _
    rw [opEq]
    omega
  have cap : (FieldRAM.run code input fuel).fieldSpace ≤ input.fields.length+25*(f.natDegree+1)^2 := by
    rw [spaceEq]
    exact spaceBound
  cases out with
  | mk n a =>
    rcases accepted with ⟨h,prime⟩|⟨h,composite⟩
    · refine ⟨fuel,true,lifted,done,?_,?_,charges,cap⟩
      · exact outEq.trans (by change n=[1] at h; change a=[] at empty; subst n; subst a; rfl)
      · simp [prime]
    · refine ⟨fuel,false,lifted,done,?_,?_,charges,cap⟩
      · exact outEq.trans (by change n=[0] at h; change a=[] at empty; subst n; subst a; rfl)
      · simp [composite]

/-- The sampler's dense output has the header consumed by the fixed test.
The sampling charge on this path is exactly the earlier d draws. -/
theorem countedSampledProposalIpt_correct {F : Type*} [Field F] [Fintype F]
    {d : ℕ} (hd : 0<d) (c : Fin d → F) :
    let f := monicProposal c
    let code := FrobeniusMachine.OuterEntry.fullCode (FrobeniusMachine.IPTOuter.outerBodyCode 32)
    let input : FieldRAM.Input F := ⟨[Fintype.card F,d+1],polynomialCoefficients f⟩
    ∃ (fuel : ℕ) (b : Bool),
      let z := FieldRAM.run code input fuel
      continueCountedKernel (liftFieldProgram code) fuel (FieldRAM.initial input,d) = PMF.pure (z,d) ∧
      z.status=.done ∧ FieldRAM.readOutput z=⟨[b.toNat],[]⟩ ∧
      (b=true ↔ Irreducible f) ∧
      totalFieldOperations (z,d) ≤ d+25*d^3*Nat.size (Fintype.card F) ∧
      z.fieldSpace ≤ input.fields.length+25*(d+1)^2 := by
  have deg := monicProposal_natDegree c
  have pos : 0 < (monicProposal c).natDegree := deg.symm ▸ hd
  simpa only [polynomialInput,List.map_cons,List.map_nil,List.singleton_append,
    List.flatten_cons,List.flatten_nil,List.append_nil,deg] using
    countedIrreducibilityTest_correct (monicProposal c) (monicProposal_monic c) pos d

end ANTLocal.Ch20.Proposal
end


@[expose] public section
namespace ANTLocal.Ch20.Proposal.RejectionLoop

open scoped ENNReal BigOperators

/-- The distribution obtained by executing a given number of actual steps from
one state. It agrees definitionally with the counted FieldRAM continuation. -/
noncomputable def runPrefix {S : Type*} (step : S → PMF S) (k : ℕ) (s : S) : PMF S :=
  (fun p : PMF S ↦ p.bind step)^[k] (PMF.pure s)

theorem prefix_zero {S : Type*} (step : S → PMF S) (s : S) :
    runPrefix step 0 s = PMF.pure s := rfl

theorem prefix_succ {S : Type*} (step : S → PMF S) (k : ℕ) (s : S) :
    runPrefix step (k+1) s = (runPrefix step k s).bind step := by
  exact Function.iterate_succ_apply' _ _ _

theorem prefix_add {S : Type*} (step : S → PMF S) (k l : ℕ) (s : S) :
    runPrefix step (k+l) s = (runPrefix step k s).bind (fun t ↦ runPrefix step l t) := by
  induction l with
  | zero => exact (PMF.bind_pure _).symm
  | succ l ih =>
    rw [Nat.add_succ,prefix_succ,ih,PMF.bind_bind]
    congr 1
    funext t
    rw [prefix_succ]

theorem prefix_absorb {S : Type*} (step : S → PMF S) (k : ℕ) (s : S)
    (absorb : step s=PMF.pure s) :
    runPrefix step k s = PMF.pure s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prefix_succ,ih,PMF.pure_bind,absorb]

/-- Each actual trial executes a fixed sampling prefix and a coefficient-dependent
tail. On rejection the resulting state satisfies the next trial's ready predicate.
The ready predicate may leave earlier operation counts and scratch values arbitrary. -/
structure TrialTrace {S A : Type*} (step : S → PMF S) (draw : PMF A)
    (accept : A → Bool) where
  Ready : S → Prop
  sampleFuel : ℕ
  samplePos : 0 < sampleFuel
  sampleState : S → A → S
  tailFuel : S → A → ℕ
  finishState : S → A → S
  sampleLaw : ∀ s, Ready s →
    runPrefix step sampleFuel s = draw.map (sampleState s)
  tailLaw : ∀ s, Ready s → ∀ a,
    runPrefix step (tailFuel s a) (sampleState s a) = PMF.pure (finishState s a)
  restart : ∀ s, Ready s → ∀ a, accept a = false → Ready (finishState s a)

variable {S A : Type*} {step : S → PMF S} {draw : PMF A} {accept : A → Bool}

theorem TrialTrace.prefix_bind_sampling (T : TrialTrace step draw accept) {s : S}
    (ready : T.Ready s) (n : ℕ) :
    runPrefix step (T.sampleFuel+n) s =
      draw.bind (fun a ↦ runPrefix step n (T.sampleState s a)) := by
  rw [prefix_add,T.sampleLaw s ready,PMF.bind_map]
  rfl

theorem TrialTrace.prefix_after_tail (T : TrialTrace step draw accept) {s : S}
    (ready : T.Ready s) (a : A) (n : ℕ) :
    runPrefix step (T.tailFuel s a+n) (T.sampleState s a) =
      runPrefix step n (T.finishState s a) := by
  rw [prefix_add,T.tailLaw s ready a,PMF.pure_bind]

open scoped Classical in
/-- The observation is absent while the coefficients are drawn. An accepted word
halts with that observation exactly when the word belongs to the target event. -/
structure EventTrace (T : TrialTrace step draw accept) (event : Set S) (hit : Set A) : Prop where
  noSample : ∀ s, T.Ready s → ∀ n < T.sampleFuel,
    Disjoint (runPrefix step n s).support event
  partialTail : ∀ s, T.Ready s → ∀ a, ∀ n < T.tailFuel s a,
    (runPrefix step n (T.sampleState s a)).toOuterMeasure event ≤
      (if accept a = true then (if a ∈ hit then 1 else 0) else 0)
  accepted : ∀ s, T.Ready s → ∀ a, accept a = true →
    (T.finishState s a ∈ event ↔ a ∈ hit)
  absorbed : ∀ s, T.Ready s → ∀ a, accept a = true →
    step (T.finishState s a) = PMF.pure (T.finishState s a)
  miss : ∀ a, accept a = false → a ∉ hit

/-- Single-trial probability of taking the restart branch. -/
noncomputable def rejectionMass {A : Type*} (draw : PMF A) (accept : A → Bool) : ℝ≥0∞ :=
  draw.toOuterMeasure {a | accept a = false}

private theorem EventTrace.sample_zero {T : TrialTrace step draw accept} {event : Set S}
    {hit : Set A} (H : EventTrace T event hit) {s : S} (ready : T.Ready s)
    {n : ℕ} (small : n < T.sampleFuel) :
    (runPrefix step n s).toOuterMeasure event = 0 :=
  (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr (H.noSample s ready n small)

open scoped Classical in
private theorem EventTrace.accepted_mass {T : TrialTrace step draw accept} {event : Set S}
    {hit : Set A} (H : EventTrace T event hit) {s : S} (ready : T.Ready s)
    (a : A) (yes : accept a = true) (remain : ℕ) :
    (runPrefix step remain (T.finishState s a)).toOuterMeasure event =
      (if a ∈ hit then 1 else 0) := by
  classical
  rw [prefix_absorb step remain _ (H.absorbed s ready a yes),PMF.toOuterMeasure_pure_apply]
  simp only [Set.indicator_apply,Pi.one_apply,H.accepted s ready a yes]

open scoped Classical in
private theorem weighted_hit_step {T : TrialTrace step draw accept} {event : Set S} {hit : Set A}
    (H : EventTrace T event hit) (v : ℝ≥0∞) :
    (∑' a : A, draw a * (if accept a = true then (if a ∈ hit then 1 else 0) else v)) =
      draw.toOuterMeasure hit + rejectionMass draw accept * v := by
  classical
  have split (a : A) :
      draw a * (if accept a = true then (if a ∈ hit then 1 else 0) else v) =
        hit.indicator draw a + {a : A | accept a = false}.indicator draw a * v := by
    cases e : accept a
    · have bad := H.miss a e
      simp [e,Set.indicator_apply,bad]
    · by_cases h : a ∈ hit <;> simp [e,Set.indicator_apply,h]
  simp only [split,ENNReal.tsum_add,ENNReal.tsum_mul_right,rejectionMass,PMF.toOuterMeasure_apply]

private theorem weighted_series_succ (p r : ℝ≥0∞) :
    p + r * (∑' n : ℕ, r^n*p) = ∑' n : ℕ, r^n*p := by
  calc
    p + r * (∑' n : ℕ, r^n*p) = (r^0*p) + ∑' n : ℕ, r^(n+1)*p := by
      rw [pow_zero,one_mul,← ENNReal.tsum_mul_left]
      congr 1
      apply tsum_congr
      intro n
      rw [pow_succ']
      exact (mul_assoc _ _ _).symm
    _ = _ := (tsum_eq_zero_add' (f := fun n : ℕ ↦ r^n*p) ENNReal.summable).symm

private theorem weighted_partial_succ (p r : ℝ≥0∞) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), r^i*p) =
      p+r*(∑ i ∈ Finset.range n, r^i*p) := by
  rw [Finset.sum_range_succ',pow_zero,one_mul,Finset.mul_sum,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ',mul_assoc]

private theorem EventTrace.prefix_upper {T : TrialTrace step draw accept} {event : Set S}
    {hit : Set A} (H : EventTrace T event hit) (n : ℕ) (s : S) (ready : T.Ready s) :
    (runPrefix step n s).toOuterMeasure event ≤
      ∑' k : ℕ, (rejectionMass draw accept)^k * draw.toOuterMeasure hit := by
  classical
  let p := draw.toOuterMeasure hit
  let r := rejectionMass draw accept
  let v := ∑' k : ℕ, r^k*p
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    change (runPrefix step n s).toOuterMeasure event ≤ v
    by_cases h : n < T.sampleFuel
    · rw [H.sample_zero ready h]; exact bot_le
    · let left := n-T.sampleFuel
      have split : n=T.sampleFuel+left := by dsimp [left];omega
      rw [split,T.prefix_bind_sampling ready left,PMF.toOuterMeasure_bind_apply]
      have point (a : A) :
          (runPrefix step left (T.sampleState s a)).toOuterMeasure event ≤
            (if accept a = true then (if a ∈ hit then 1 else 0) else v) := by
        by_cases early : left < T.tailFuel s a
        · apply (H.partialTail s ready a left early).trans
          by_cases e : accept a = true <;> simp [e]
        · let rest := left - T.tailFuel s a
          have time : left = T.tailFuel s a+rest := by dsimp [rest];omega
          rw [time,T.prefix_after_tail ready]
          cases e : accept a
          · simp only [e,Bool.false_eq_true,if_false]
            apply ih rest
            · have positive := T.samplePos
              dsimp [rest,left];omega
            · exact T.restart s ready a e
          · rw [H.accepted_mass ready a e]
            simp [e]
      calc
        _ ≤ ∑' a : A, draw a * (if accept a = true then (if a ∈ hit then 1 else 0) else v) :=
          ENNReal.tsum_le_tsum fun a ↦ mul_le_mul_left' (point a) _
        _ = p+r*v := weighted_hit_step H v
        _ = v := weighted_series_succ p r

private theorem EventTrace.threshold_lower [Fintype A] {T : TrialTrace step draw accept}
    {event : Set S} {hit : Set A} (H : EventTrace T event hit) (n : ℕ) (s : S)
    (ready : T.Ready s) :
    ∃ cutoff : ℕ, ∀ fuel ≥ cutoff,
      (∑ i ∈ Finset.range n, (rejectionMass draw accept)^i * draw.toOuterMeasure hit) ≤
        (runPrefix step fuel s).toOuterMeasure event := by
  classical
  let p := draw.toOuterMeasure hit
  let r := rejectionMass draw accept
  induction n generalizing s with
  | zero =>
    refine ⟨0,fun _ _ ↦ ?_⟩
    simp
  | succ n ih =>
    let v := ∑ i ∈ Finset.range n, r^i*p
    have per (a : A) : ∃ cutoff : ℕ, ∀ fuel ≥ cutoff,
        (if accept a = true then (if a ∈ hit then 1 else 0) else v) ≤
          (runPrefix step fuel (T.sampleState s a)).toOuterMeasure event := by
      cases e : accept a
      · obtain ⟨k,test⟩ := ih _ (T.restart s ready a e)
        refine ⟨T.tailFuel s a+k,fun m hm ↦ ?_⟩
        have split : m=T.tailFuel s a+(m-T.tailFuel s a) := by omega
        rw [split,T.prefix_after_tail ready]
        simpa only [e,Bool.false_eq_true,if_false] using test _ (by omega)
      · refine ⟨T.tailFuel s a,fun m hm ↦ ?_⟩
        have split : m=T.tailFuel s a+(m-T.tailFuel s a) := by omega
        rw [split,T.prefix_after_tail ready,H.accepted_mass ready a e]
        simp [e]
    choose delay test using per
    refine ⟨T.sampleFuel+Finset.univ.sup delay,fun fuel big ↦ ?_⟩
    have split : fuel=T.sampleFuel+(fuel-T.sampleFuel) := by omega
    rw [split,T.prefix_bind_sampling ready,PMF.toOuterMeasure_bind_apply]
    change (∑ i ∈ Finset.range (n+1), r^i*p) ≤ _
    rw [weighted_partial_succ,← weighted_hit_step H v]
    apply ENNReal.tsum_le_tsum
    intro a
    apply mul_le_mul_left'
    apply test
    have bound : delay a ≤ Finset.univ.sup delay := Finset.le_sup (Finset.mem_univ a)
    omega

/-- The supremum of actual prefix observations is the sum over first successful
rounds. The proof bounds all prefixes and reaches each finite partial sum using
the finitely many possible first-word delays, without padding the machine. -/
theorem EventTrace.limit_law [Fintype A] {T : TrialTrace step draw accept}
    {event : Set S} {hit : Set A} (H : EventTrace T event hit) (s : S) (ready : T.Ready s) :
    (⨆ fuel : ℕ, (runPrefix step fuel s).toOuterMeasure event) =
      ∑' n : ℕ, (rejectionMass draw accept)^n * draw.toOuterMeasure hit := by
  apply le_antisymm
  · exact iSup_le fun n ↦ H.prefix_upper n s ready
  · rw [ENNReal.tsum_eq_iSup_nat]
    apply iSup_le
    intro n
    obtain ⟨k,lower⟩ := H.threshold_lower n s ready
    exact (lower k le_rfl).trans (le_iSup (fun fuel : ℕ ↦ (runPrefix step fuel s).toOuterMeasure event) k)

end ANTLocal.Ch20.Proposal.RejectionLoop
end


@[expose] public section
namespace ANTLocal.Ch20.Proposal.RejectionLoop

open scoped ENNReal

/-- States already realizing an absorbing observation continue to contribute the
same probability in every longer physical prefix. -/
theorem prefix_event_mono {S : Type*} (step : S → PMF S) (event : Set S)
    (persist : ∀ x ∈ event, step x = PMF.pure x) (s : S) {n m : ℕ} (h : n ≤ m) :
    (runPrefix step n s).toOuterMeasure event ≤ (runPrefix step m s).toOuterMeasure event := by
  classical
  rw [show m = n+(m-n) by omega,prefix_add,PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_apply]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x ∈ event
  · rw [Set.indicator_of_mem hx,prefix_absorb step (m-n) x (persist x hx),
      PMF.toOuterMeasure_pure_apply,if_pos hx,mul_one]
  · rw [Set.indicator_of_notMem hx]
    exact bot_le

/-- It is sufficient to know the endpoints of sampling and of the test.
Absorption rules out additional completed observations earlier in a trial. -/
theorem EventTrace.ofEndpoints {S A : Type*} {step : S → PMF S} {draw : PMF A}
    {accept : A → Bool} (T : TrialTrace step draw accept)
    (event : Set S) (hit : Set A)
    (persist : ∀ x ∈ event, step x = PMF.pure x)
    (readyIdle : ∀ x, T.Ready x → x ∉ event)
    (sampleIdle : ∀ x, T.Ready x → ∀ a, T.sampleState x a ∉ event)
    (accepted : ∀ x, T.Ready x → ∀ a, accept a = true →
      (T.finishState x a ∈ event ↔ a ∈ hit))
    (absorb : ∀ x, T.Ready x → ∀ a, accept a = true →
      step (T.finishState x a) = PMF.pure (T.finishState x a))
    (miss : ∀ a, accept a = false → a ∉ hit) :
    EventTrace T event hit := by
  classical
  refine ⟨?_,?_,accepted,absorb,miss⟩
  · intro x good n small
    apply (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mp
    apply le_antisymm _ bot_le
    have full : (runPrefix step T.sampleFuel x).toOuterMeasure event = 0 := by
      rw [T.sampleLaw x good,PMF.toOuterMeasure_map_apply]
      have he : T.sampleState x ⁻¹' event = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun a ↦ sampleIdle x good a)
      simp [he]
    exact (prefix_event_mono step event persist x small.le).trans (le_of_eq full)
  · intro x good a n small
    have before := prefix_event_mono step event persist (T.sampleState x a) small.le
    rw [T.tailLaw x good a,PMF.toOuterMeasure_pure_apply] at before
    cases flag : accept a
    · have idle := readyIdle _ (T.restart x good a flag)
      simpa only [flag, Bool.false_eq_true, if_false, if_neg idle] using before
    · have exactHit := accepted x good a flag
      simpa only [flag, if_true, exactHit] using before


end ANTLocal.Ch20.Proposal.RejectionLoop
end


@[expose] public section
namespace ANTLocal.Ch20.Proposal.RejectionLoop

open ANTLocal.Computation ANTLocal.Ch19
open scoped ENNReal

variable {F : Type*} [Field F] [Fintype F] {A : Type*}
variable {code : RandomFieldRAM.Program} {draw : PMF A} {accept : A → Bool}

/-- The counted run has the same physical-state marginal as the uncounted run. -/
theorem countedRun_marginal (code : RandomFieldRAM.Program) (I : FieldRAM.Input F) (n : ℕ) :
    (countedRandomRun code I n).map Prod.fst = RandomFieldRAM.run code I n := by
  induction n with
  | zero => simp [countedRandomRun,RandomFieldRAM.run,PMF.pure_map]
  | succ n ih =>
    rw [countedRandomRun,RandomFieldRAM.run,PMF.map_bind,← ih,PMF.bind_map]
    congr 1
    funext z
    simp only [countedRandomStep,PMF.map_comp,Function.comp_def]
    exact PMF.map_id _

/-- Running a counted program from the original input is an instance of
continuing the actual step kernel from a particular state. -/
theorem countedRun_eq_runPrefix (code : RandomFieldRAM.Program) (I : FieldRAM.Input F)
    (n : ℕ) :
    countedRandomRun code I n =
      runPrefix (countedRandomStep code) n (FieldRAM.initial I,0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [countedRandomRun,prefix_succ,ih]

/-- A done state is absorbing, including its accumulated draw count. -/
theorem countedDone_absorb (code : RandomFieldRAM.Program) (s : FieldRAM.State F × ℕ)
    (done : s.1.status = .done) :
    countedRandomStep code s = PMF.pure s := by
  rcases s with ⟨base,n⟩
  change base.status = .done at done
  simp [countedRandomStep,RandomFieldRAM.step,done,PMF.pure_map]

/-- The only state observations required for termination and exact returned
values are the two running endpoints and the output of accepted words. -/
structure CountedTrialEvents (T : TrialTrace (countedRandomStep (F := F) code) draw accept)
    (output : A → FieldRAM.Output F) : Prop where
  readyRunning : ∀ s, T.Ready s → s.1.status = .running
  sampledRunning : ∀ s, T.Ready s → ∀ a, (T.sampleState s a).1.status = .running
  completed : ∀ s, T.Ready s → ∀ a, accept a = true →
    (T.finishState s a).1.status = .done ∧ FieldRAM.readOutput (T.finishState s a).1 = output a

variable {T : TrialTrace (countedRandomStep (F := F) code) draw accept} {output : A → FieldRAM.Output F}

theorem CountedTrialEvents.doneTrace (H : CountedTrialEvents T output) :
    EventTrace T {s | s.1.status = .done} {a | accept a = true} := by
  apply EventTrace.ofEndpoints T
  · intro x hx; exact countedDone_absorb code x hx
  · intro x hg; simp [H.readyRunning x hg]
  · intro x hg a; simp [H.sampledRunning x hg a]
  · intro x hg a yes; simp [yes,(H.completed x hg a yes).1]
  · intro x hg a yes; exact countedDone_absorb code _ (H.completed x hg a yes).1
  · intro a no; simp [no]

theorem CountedTrialEvents.outputTrace (H : CountedTrialEvents T output) (o : FieldRAM.Output F) :
    EventTrace T {s | s.1.status = .done ∧ FieldRAM.readOutput s.1 = o}
      {a | accept a = true ∧ output a = o} := by
  apply EventTrace.ofEndpoints T
  · intro x hx; exact countedDone_absorb code x hx.1
  · intro x hg; simp [H.readyRunning x hg]
  · intro x hg a; simp [H.sampledRunning x hg a]
  · intro x hg a yes
    obtain ⟨done,value⟩ := H.completed x hg a yes
    simp [yes,done,value]
  · intro x hg a yes; exact countedDone_absorb code _ (H.completed x hg a yes).1
  · intro a no; simp [no]

/-- A deterministic initialization can precede the first trial. Since the
event is absorbing and the ready state has no observation, earlier startup
prefixes contribute no observation either. -/
theorem EventTrace.after_entry_limit {S : Type*} {A : Type*} [Fintype A]
    {step : S → PMF S} {draw : PMF A} {accept : A → Bool}
    {T : TrialTrace step draw accept} {event : Set S} {hit : Set A}
    (H : EventTrace T event hit) (persist : ∀ x ∈ event, step x = PMF.pure x)
    (start s : S) (entry : ℕ) (ready : T.Ready s)
    (enter : runPrefix step entry start = PMF.pure s) :
    (⨆ n : ℕ, (runPrefix step n start).toOuterMeasure event) =
      ∑' n : ℕ, (rejectionMass draw accept)^n * draw.toOuterMeasure hit := by
  have transfer (n : ℕ) : runPrefix step (entry+n) start = runPrefix step n s := by
    rw [prefix_add,enter,PMF.pure_bind]
  apply le_antisymm
  · apply iSup_le
    intro n
    by_cases after : entry ≤ n
    · rw [show n = entry+(n-entry) by omega,transfer]
      exact H.prefix_upper _ _ ready
    · have prior : (runPrefix step n start).toOuterMeasure event ≤
          (runPrefix step entry start).toOuterMeasure event :=
        prefix_event_mono step event persist start (by omega)
      rw [enter,← prefix_zero step s,H.sample_zero ready T.samplePos] at prior
      exact prior.trans bot_le
  · rw [← H.limit_law s ready]
    apply iSup_le
    intro n
    rw [← transfer]
    exact le_iSup (fun k : ℕ ↦ (runPrefix step k start).toOuterMeasure event) (entry+n)

/-- An event on the physical state is computed equivalently using the counted
run and the preimage of the event under the projection that omits the draw count. -/
theorem counted_event_mass (code : RandomFieldRAM.Program) (I : FieldRAM.Input F)
    (n : ℕ) (event : Set (FieldRAM.State F)) :
    (RandomFieldRAM.run code I n).toOuterMeasure event =
      (countedRandomRun code I n).toOuterMeasure (Prod.fst ⁻¹' event) := by
  rw [← countedRun_marginal,PMF.toOuterMeasure_map_apply]

theorem CountedTrialEvents.done_law [Fintype A] (H : CountedTrialEvents T output)
    (I : FieldRAM.Input F) (entry : ℕ) (s : FieldRAM.State F × ℕ) (ready : T.Ready s)
    (enter : countedRandomRun code I entry = PMF.pure s) :
    (⨆ n : ℕ, RandomFieldRAM.doneProbability code I n) =
      ∑' n : ℕ, (rejectionMass draw accept)^n * draw.toOuterMeasure {a | accept a = true} := by
  have measureEq (n : ℕ) : RandomFieldRAM.doneProbability code I n =
      (RandomFieldRAM.run code I n).toOuterMeasure {x | x.status = .done} := by
    classical
    simp only [RandomFieldRAM.doneProbability,PMF.toOuterMeasure_apply,Set.indicator_apply,
      Set.mem_setOf_eq]
  simp only [measureEq,counted_event_mass,countedRun_eq_runPrefix] at enter ⊢
  exact H.doneTrace.after_entry_limit
    (fun x hx ↦ countedDone_absorb code x hx) _ s entry ready enter

theorem CountedTrialEvents.output_law [Fintype A] (H : CountedTrialEvents T output)
    (I : FieldRAM.Input F) (entry : ℕ) (s : FieldRAM.State F × ℕ) (ready : T.Ready s)
    (enter : countedRandomRun code I entry = PMF.pure s) (o : FieldRAM.Output F) :
    RandomFieldRAM.outputProbability code I o =
      ∑' n : ℕ, (rejectionMass draw accept)^n *
        draw.toOuterMeasure {a | accept a = true ∧ output a = o} := by
  classical
  have measureEq (n : ℕ) :
      (∑' x : FieldRAM.State F, if x.status = .done ∧ FieldRAM.readOutput x = o then
        RandomFieldRAM.run code I n x else 0) =
      (RandomFieldRAM.run code I n).toOuterMeasure
        {x | x.status = .done ∧ FieldRAM.readOutput x = o} := by
    classical
    simp only [PMF.toOuterMeasure_apply,Set.indicator_apply,Set.mem_setOf_eq]
  simp only [RandomFieldRAM.outputProbability,measureEq,counted_event_mass,countedRun_eq_runPrefix] at enter ⊢
  exact (H.outputTrace o).after_entry_limit
    (fun x hx ↦ countedDone_absorb code x hx.1) _ s entry ready enter

/-- Every supported terminal state satisfies every property shared by the
accepted words' outputs. -/
theorem CountedTrialEvents.outputs_sound [Fintype A] (H : CountedTrialEvents T output)
    (I : FieldRAM.Input F) (entry : ℕ) (s : FieldRAM.State F × ℕ) (ready : T.Ready s)
    (enter : countedRandomRun code I entry = PMF.pure s) (spec : FieldRAM.Output F → Prop)
    (each : ∀ a, accept a = true → spec (output a)) (fuel : ℕ) (z : FieldRAM.State F)
    (hz : z ∈ (RandomFieldRAM.run code I fuel).support) (done : z.status = .done) :
    spec (FieldRAM.readOutput z) := by
  classical
  by_contra fail
  let o := FieldRAM.readOutput z
  have empty : {a | accept a = true ∧ output a = o} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro a ⟨yes,eq⟩
    have h := each a yes
    rw [eq] at h
    exact fail h
  have zero := H.output_law I entry s ready enter o
  have zeromass : draw.toOuterMeasure (∅ : Set A) = 0 := by simp
  simp only [empty, zeromass, mul_zero, tsum_zero] at zero
  let score (n : ℕ) := ∑' x : FieldRAM.State F,
    if x.status = .done ∧ FieldRAM.readOutput x = o then RandomFieldRAM.run code I n x else 0
  change (⨆ n, score n) = 0 at zero
  have cap : score fuel ≤ 0 := (le_iSup score fuel).trans zero.le
  have point : RandomFieldRAM.run code I fuel z ≤ score fuel := by
    have m := ENNReal.le_tsum (f := fun x : FieldRAM.State F ↦
      if x.status = .done ∧ FieldRAM.readOutput x = o then RandomFieldRAM.run code I fuel x else 0) z
    simpa only [score,done,true_and,show FieldRAM.readOutput z = o from rfl,if_true] using m
  change RandomFieldRAM.run code I fuel z ≠ 0 at hz
  exact hz (nonpos_iff_eq_zero.mp (point.trans cap))


end ANTLocal.Ch20.Proposal.RejectionLoop
end


@[expose] public section
namespace ANTLocal.Ch20.Proposal.RejectionLoop

open Polynomial ANTLocal.Computation ANTLocal.Ch19
open scoped ENNReal

variable {F : Type*} [Field F] [Fintype F]

/-- Encode a polynomial using exactly the source generator's output protocol. -/
noncomputable def wordOutput (d : ℕ) (c : Fin d → F) : FieldRAM.Output F :=
  ⟨[], polynomialCoefficients (monicProposal c)⟩

private noncomputable def acceptedWordsEquiv (d : ℕ) (accept : (Fin d → F) → Bool)
    (hAccept : ∀ a, accept a = true ↔ Irreducible (monicProposal a)) :
    {a : Fin d → F // accept a = true} ≃ {p : MonicDegreeEq F d // Irreducible p.val} :=
  ((monicProposalEquiv F d).trans {
    toFun := fun f ↦ MonicDegreeEq.mk f.val f.property.1 f.property.2
    invFun := fun f ↦ ⟨f.val,f.monic,f.natDegree⟩
    left_inv := fun f ↦ Subtype.ext rfl
    right_inv := fun f ↦ Subtype.ext rfl }).subtypeEquiv hAccept

/-- The actual coefficient-word acceptance probability is the irreducible
density from Chapter 19. -/
theorem wordAcceptMass (d : ℕ) (accept : (Fin d → F) → Bool)
    (hAccept : ∀ a, accept a = true ↔ Irreducible (monicProposal a)) :
    (drawCoefficients F d).toOuterMeasure {a | accept a = true} =
      (Polynomial.numberOfMonicIrreducibles F d : ℝ≥0∞)/(Fintype.card F : ℝ≥0∞)^d := by
  classical
  let good : Set (Fin d → F) := {a | accept a = true}
  have count : Fintype.card good = Polynomial.numberOfMonicIrreducibles F d := by
    change Fintype.card good = Nat.card {p : MonicDegreeEq F d // Irreducible p.val}
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (acceptedWordsEquiv d accept hAccept)
  change (drawCoefficients F d).toOuterMeasure good = _
  rw [drawCoefficients_uniform,PMF.toOuterMeasure_uniformOfFintype_apply,count]
  simp

/-- The rejection probability is the same as for the previously verified
physical proposal draw followed by its algebraic acceptance predicate. -/
theorem wordRejectMass (d : ℕ) (accept : (Fin d → F) → Bool)
    (hAccept : ∀ a, accept a = true ↔ Irreducible (monicProposal a)) :
    rejectionMass (drawCoefficients F d) accept = candidateAcceptance F d false := by
  let P := (drawCoefficients F d).map accept
  have r : rejectionMass (drawCoefficients F d) accept = P false := by
    rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    rfl
  have v : (drawCoefficients F d).toOuterMeasure {a | accept a = true} = P true := by
    rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    rfl
  have total := P.tsum_coe
  rw [tsum_fintype,Fintype.sum_bool] at total
  have other : P false = 1-P true := by rw [←total]; simp [P.apply_ne_top]
  obtain ⟨yes,no⟩ := candidateAcceptance_masses F d
  rw [r,other,←v,wordAcceptMass d accept hAccept,no]

/-- The geometric multiplier for the actual restart branch. -/
theorem wordTrialMean (d : ℕ) (hd : 0<d) (accept : (Fin d → F) → Bool)
    (hAccept : ∀ a, accept a = true ↔ Irreducible (monicProposal a)) :
    let m := ∑' n : ℕ, (rejectionMass (drawCoefficients F d) accept)^n
    m = (Fintype.card F : ℝ≥0∞)^d / Polynomial.numberOfMonicIrreducibles F d ∧ m ≤ 2*d := by
  simpa only [wordRejectMass d accept hAccept,missedTrials_probability] using
    expected_proposals_eq_and_le F d hd

private theorem irreducible_count_ne_zero (d : ℕ) (hd : 0<d) :
    (Polynomial.numberOfMonicIrreducibles F d : ℝ≥0∞) ≠ 0 := by
  have count := _root_.Ch19.pow_le_two_mul_mul_numberOfMonicIrreducibles F d hd
  have pos : 0 < Polynomial.numberOfMonicIrreducibles F d := by
    by_contra! no
    have hz : Polynomial.numberOfMonicIrreducibles F d = 0 := by omega
    rw [hz,mul_zero] at count
    exact (Nat.not_lt.mpr count) (pow_pos Fintype.card_pos d)
  exact_mod_cast pos.ne'

/-- The polynomial serialization used by the field machine is injective. -/
private theorem word_coefficients_injective :
    Function.Injective (polynomialCoefficients (R := F)) := by
  intro f g e
  have degree : f.natDegree=g.natDegree := by
    have h := congrArg List.length e
    simpa only [polynomialCoefficients,List.length_ofFn,Nat.add_right_cancel_iff] using h
  ext i
  by_cases hi : i < f.natDegree+1
  · have hg : i < g.natDegree+1 := degree ▸ hi
    have get := congrArg (fun l : List F ↦ l[i]?) e
    simpa only [polynomialCoefficients,List.getElem?_ofFn,hi,hg,dif_pos,Option.some.injEq] using get
  · have hf : f.natDegree < i := by omega
    have hg : g.natDegree < i := degree ▸ hf
    rw [coeff_eq_zero_of_natDegree_lt hf,coeff_eq_zero_of_natDegree_lt hg]

private theorem word_hit_mass (d : ℕ) (accept : (Fin d → F) → Bool)
    (hAccept : ∀ a, accept a = true ↔ Irreducible (monicProposal a))
    (f : F[X]) (monic : f.Monic) (irred : Irreducible f) (degree : f.natDegree=d) :
    (drawCoefficients F d).toOuterMeasure
      {a | accept a = true ∧ wordOutput d a = ⟨[], polynomialCoefficients f⟩} =
        ((Fintype.card F : ℝ≥0∞)^d)⁻¹ := by
  classical
  let c := (monicProposalEquiv F d).symm ⟨f,monic,degree⟩
  have word : monicProposal c=f :=
    congrArg Subtype.val ((monicProposalEquiv F d).apply_symm_apply ⟨f,monic,degree⟩)
  have relevant :
      {a | accept a = true ∧ wordOutput d a = ⟨[], polynomialCoefficients f⟩} = {c} := by
    ext a
    change (accept a = true ∧ wordOutput d a = ⟨[], polynomialCoefficients f⟩) ↔ a=c
    constructor
    · intro h
      apply monicProposal_injective
      have hfields := congrArg FieldRAM.Output.fields h.2
      exact (word_coefficients_injective hfields).trans word.symm
    · rintro rfl
      exact ⟨(hAccept c).mpr (word.symm ▸ irred),by simp [wordOutput,word]⟩
  rw [relevant,PMF.toOuterMeasure_apply_singleton,drawCoefficients_uniform]
  simp [PMF.uniformOfFintype_apply]

private theorem count_canonical_irreducibles (d : ℕ) :
    Nat.card {f : F[X] // f.Monic ∧ Irreducible f ∧ f.natDegree=d} =
      Polynomial.numberOfMonicIrreducibles F d :=
  Nat.card_congr {
    toFun := fun f ↦ ⟨MonicDegreeEq.mk f.val f.property.1 f.property.2.2,f.property.2.1⟩
    invFun := fun f ↦ ⟨f.val.val,f.val.monic,f.property,f.val.natDegree⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }

variable {code : RandomFieldRAM.Program} {d : ℕ} {accept : (Fin d → F) → Bool}
variable {T : TrialTrace (countedRandomStep (F := F) code) (drawCoefficients F d) accept}

/-- Almost-sure termination of the counted machine from an actual trial
certificate and the strictly positive irreducible density. -/
theorem CountedTrialEvents.word_done
    (H : CountedTrialEvents T (wordOutput d)) (hd : 0<d)
    (hAccept : ∀ a, accept a = true ↔ Irreducible (monicProposal a))
    (I : FieldRAM.Input F) (entry : ℕ) (s : FieldRAM.State F × ℕ) (ready : T.Ready s)
    (enter : countedRandomRun code I entry = PMF.pure s) :
    (⨆ n : ℕ, RandomFieldRAM.doneProbability code I n) = 1 := by
  rw [H.done_law I entry s ready enter,ENNReal.tsum_mul_right,
    (wordTrialMean d hd accept hAccept).1,wordAcceptMass d accept hAccept]
  let Q : ℝ≥0∞ := (Fintype.card F : ℝ≥0∞)^d
  let J : ℝ≥0∞ := Polynomial.numberOfMonicIrreducibles F d
  change Q/J*(J/Q)=1
  have hQ : Q≠0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  have hQt : Q≠⊤ := by dsimp [Q];finiteness
  have hJ : J≠0 := irreducible_count_ne_zero d hd
  have hJt : J≠⊤ := by dsimp [J];finiteness
  calc
    Q/J*(J/Q) = (Q*Q⁻¹)*(J*J⁻¹) := by simp only [div_eq_mul_inv];ac_rfl
    _ = 1 := by rw [ENNReal.mul_inv_cancel hQ hQt,ENNReal.mul_inv_cancel hJ hJt,one_mul]

/-- The actual machine gives every canonical degree-d irreducible output
exactly the uniform probability from the textbook. -/
theorem CountedTrialEvents.word_uniform
    (H : CountedTrialEvents T (wordOutput d)) (hd : 0<d)
    (hAccept : ∀ a, accept a = true ↔ Irreducible (monicProposal a))
    (I : FieldRAM.Input F) (entry : ℕ) (s : FieldRAM.State F × ℕ) (ready : T.Ready s)
    (enter : countedRandomRun code I entry = PMF.pure s) (f : F[X])
    (monic : f.Monic) (irred : Irreducible f) (degree : f.natDegree=d) :
    RandomFieldRAM.outputProbability code I ⟨[], polynomialCoefficients f⟩ =
      1/(Nat.card {g : F[X] // g.Monic ∧ Irreducible g ∧ g.natDegree=d} : ℝ≥0∞) := by
  rw [H.output_law I entry s ready enter,ENNReal.tsum_mul_right,
    (wordTrialMean d hd accept hAccept).1,word_hit_mass d accept hAccept f monic irred degree,
    count_canonical_irreducibles]
  let Q : ℝ≥0∞ := (Fintype.card F : ℝ≥0∞)^d
  have hQ : Q≠0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  have hQt : Q≠⊤ := by dsimp [Q];finiteness
  change (Q/_)*Q⁻¹ = _
  rw [div_eq_mul_inv,mul_right_comm,ENNReal.mul_inv_cancel hQ hQt,one_mul,one_div]

/-- Every actual supported completed prefix encodes a monic irreducible
polynomial of the requested degree. -/
theorem CountedTrialEvents.word_supported
    (H : CountedTrialEvents T (wordOutput d))
    (hAccept : ∀ a, accept a = true ↔ Irreducible (monicProposal a))
    (I : FieldRAM.Input F) (entry : ℕ) (s : FieldRAM.State F × ℕ) (ready : T.Ready s)
    (enter : countedRandomRun code I entry = PMF.pure s)
    (fuel : ℕ) (z : FieldRAM.State F) (hz : z ∈ (RandomFieldRAM.run code I fuel).support)
    (done : z.status = .done) :
    ∃ f : F[X], f.Monic ∧ Irreducible f ∧ f.natDegree = d ∧
      canonicalPolynomialOutput (FieldRAM.readOutput z) f := by
  apply H.outputs_sound I entry s ready enter (fun out ↦
    ∃ f : F[X], f.Monic ∧ Irreducible f ∧ f.natDegree = d ∧ canonicalPolynomialOutput out f) _ fuel z hz done
  intro a yes
  exact ⟨monicProposal a,monicProposal_monic a,(hAccept a).mp yes,monicProposal_natDegree a,rfl,rfl⟩


/-- Combine the exact law of the counted trials with actual prefix cost
and space bounds. The resulting contract also exposes the uncounted
machine's observations through the proved marginal identity. -/
theorem CountedTrialEvents.word_lasVegas
    (H : CountedTrialEvents T (wordOutput d)) (hd : 0 < d)
    (hAccept : ∀ a, accept a = true ↔ Irreducible (monicProposal a))
    (I : FieldRAM.Input F) (entry : ℕ) (s : FieldRAM.State F × ℕ) (ready : T.Ready s)
    (enter : countedRandomRun code I entry = PMF.pure s) (bound : ℝ≥0∞) (space : ℕ)
    (detCost : RandomFieldRAM.expectedFieldOps code I ≤ bound)
    (countCost : CountedRandomFieldRAM.expectedOperations code I ≤ bound)
    (memory : ∀ fuel z, z ∈ (countedRandomRun code I fuel).support →
      z.1.fieldSpace ≤ I.fields.length + space) :
    CountedRandomFieldRAM.LasVegasWithin code I
      (fun out ↦ ∃ f : F[X], f.Monic ∧ Irreducible f ∧ f.natDegree = d ∧
        canonicalPolynomialOutput out f) bound space ∧
      ∀ f : F[X], f.Monic → Irreducible f → f.natDegree = d →
        RandomFieldRAM.outputProbability code I ⟨[], polynomialCoefficients f⟩ =
          1/(Nat.card {g : F[X] // g.Monic ∧ Irreducible g ∧ g.natDegree = d} : ℝ≥0∞) := by
  refine ⟨⟨⟨H.word_done hd hAccept I entry s ready enter,
    H.word_supported hAccept I entry s ready enter,detCost,?_⟩,countCost⟩,
      H.word_uniform hd hAccept I entry s ready enter⟩
  intro fuel z seen
  rw [← countedRun_marginal code I fuel,PMF.mem_support_map_iff] at seen
  obtain ⟨x,hx,rfl⟩ := seen
  exact memory fuel x hx


end ANTLocal.Ch20.Proposal.RejectionLoop
end


@[expose] public section
namespace ANTLocal.Ch20.Proposal.TrialAccounting

open ANTLocal.Computation ANTLocal.Ch19
open scoped ENNReal

/-- Expectation of a nonnegative observable on a probability mass function. -/
noncomputable def mean {A : Type*} (p : PMF A) (f : A → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, p a * f a

theorem mean_mono_support {A : Type*} (p : PMF A) {f g : A → ℝ≥0∞}
    (h : ∀ a ∈ p.support, f a ≤ g a) : mean p f ≤ mean p g := by
  apply ENNReal.tsum_le_tsum
  intro a
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_left' (h a ha) _
  · have zero : p a = 0 := by rwa [PMF.mem_support_iff, not_ne_iff] at ha
    simp [zero]

theorem mean_const {A : Type*} (p : PMF A) (c : ℝ≥0∞) : mean p (fun _ ↦ c) = c := by
  unfold mean
  rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem mean_add {A : Type*} (p : PMF A) (f g : A → ℝ≥0∞) :
    mean p (fun a ↦ f a + g a) = mean p f + mean p g := by
  unfold mean
  simp only [mul_add, ENNReal.tsum_add]

theorem mean_pure {A : Type*} (a : A) (f : A → ℝ≥0∞) : mean (PMF.pure a) f = f a := by
  classical
  unfold mean
  simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul]
  rw [tsum_eq_single a]
  · simp
  · intro x h
    simp [h, Ne.symm h]

theorem mean_bind {A B : Type*} (p : PMF A) (g : A → PMF B) (f : B → ℝ≥0∞) :
    mean (p.bind g) f = mean p (fun a ↦ mean (g a) f) := by
  unfold mean
  simp only [PMF.bind_apply, ENNReal.tsum_mul_right.symm, ENNReal.tsum_mul_left.symm, mul_assoc]
  exact ENNReal.tsum_comm

theorem mean_map {A B : Type*} (p : PMF A) (g : A → B) (f : B → ℝ≥0∞) :
    mean (p.map g) f = mean p (fun a ↦ f (g a)) := by
  unfold PMF.map
  rw [mean_bind]
  simp only [Function.comp_apply, mean_pure]

private theorem erase_counted_step {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s : FieldRAM.State F × ℕ) :
    (countedRandomStep code s).map Prod.fst = RandomFieldRAM.step code s.1 := by
  unfold countedRandomStep
  rw [PMF.map_comp]
  change (RandomFieldRAM.step code s.1).map id = _
  exact PMF.map_id _

/-- Erasing draw counters preserves the actual finite-prefix law. -/
theorem erase_counted_run {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (input : FieldRAM.Input F) (fuel : ℕ) :
    (countedRandomRun code input fuel).map Prod.fst = RandomFieldRAM.run code input fuel := by
  induction fuel with
  | zero =>
    rw [countedRandomRun, RandomFieldRAM.run, PMF.pure_map]
  | succ k ih =>
    rw [countedRandomRun, RandomFieldRAM.run, PMF.map_bind, ← ih, PMF.bind_map]
    exact congrArg ((countedRandomRun code input k).bind) (funext (erase_counted_step code))

/-- Removing the draw charge cannot increase the expected cost of an actual run. -/
theorem expectedFieldOps_le_counted {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (input : FieldRAM.Input F) :
    RandomFieldRAM.expectedFieldOps code input ≤ CountedRandomFieldRAM.expectedOperations code input := by
  unfold RandomFieldRAM.expectedFieldOps CountedRandomFieldRAM.expectedOperations
  refine iSup_mono fun fuel ↦ ?_
  rw [← erase_counted_run code input fuel]
  change mean ((countedRandomRun code input fuel).map Prod.fst) (fun s ↦ s.fieldOps) ≤
    mean (countedRandomRun code input fuel) (fun s ↦ totalFieldOperations s)
  rw [mean_map]
  apply mean_mono_support
  intro s _
  exact_mod_cast Nat.le_add_right s.1.fieldOps s.2

private theorem touch_space_ge {F : Type*} (s : FieldRAM.State F) (addresses : List ℕ) :
    s.fieldSpace ≤ (FieldRAM.touch s addresses).fieldSpace := by
  have fold (l : List ℕ) (n : ℕ) : n ≤ l.foldl (fun a i ↦ max a (i+1)) n := by
    induction l generalizing n with
    | nil => rfl
    | cons i rest ih => exact (le_max_left n (i+1)).trans (ih _)
  exact fold addresses s.fieldSpace

private theorem arithmetic_resources {F : Type*} [Field F] (code : FieldRAM.Program)
    (s : FieldRAM.State F) :
    s.fieldSpace ≤ (FieldRAM.step code s).fieldSpace ∧ s.fieldOps ≤ (FieldRAM.step code s).fieldOps := by
  classical
  have store (atCell : ℕ) (v : F) (addrs : List ℕ) (cost : ℕ) :
      s.fieldSpace ≤ (FieldRAM.nextField s atCell v addrs cost).fieldSpace ∧
        s.fieldOps ≤ (FieldRAM.nextField s atCell v addrs cost).fieldOps :=
    ⟨touch_space_ge _ _, Nat.le_add_right _ _⟩
  by_cases live : s.status = .running
  · rw [FieldRAM.step, if_neg (not_ne_iff.mpr live)]
    cases get : code[s.pc]? with
    | none => exact ⟨le_rfl, le_rfl⟩
    | some instr =>
      cases instr <;> dsimp only <;> first | exact ⟨le_rfl,le_rfl⟩ | exact store _ _ _ _ | skip
      case fieldInv dst addr =>
        by_cases unit : IsUnit (s.fields (s.naturals addr))
        · rw [dif_pos unit]; exact store _ _ _ _
        · rw [dif_neg unit]; exact ⟨le_rfl,le_rfl⟩
      case branchFieldZero addr yes no =>
        constructor
        · exact touch_space_ge ({s with pc := (if s.fields (s.naturals addr)=0 then yes else no), fieldOps := s.fieldOps+1} : FieldRAM.State F) _
        · change s.fieldOps ≤ s.fieldOps+1
          exact Nat.le_succ _
      case halt => exact ⟨le_max_left _ _, le_rfl⟩
  · rw [FieldRAM.step, if_pos live]
    exact ⟨le_rfl, le_rfl⟩

private theorem random_step_resources {F : Type*} [Field F] [Fintype F] (code : RandomFieldRAM.Program)
    (s z : FieldRAM.State F) (hit : z ∈ (RandomFieldRAM.step code s).support) :
    s.fieldSpace ≤ z.fieldSpace ∧ s.fieldOps ≤ z.fieldOps := by
  classical
  by_cases live : s.status = .running
  · unfold RandomFieldRAM.step at hit
    rw [if_neg (not_ne_iff.mpr live)] at hit
    split at hit
    · rw [PMF.support_map] at hit
      obtain ⟨v, _, rfl⟩ := hit
      exact ⟨touch_space_ge _ _,le_rfl⟩
    · rw [PMF.support_pure] at hit
      have hz : z = FieldRAM.step (RandomFieldRAM.deterministicCode code) s := hit
      rw [hz]
      exact arithmetic_resources _ _
  · unfold RandomFieldRAM.step at hit
    rw [if_pos live, PMF.support_pure] at hit
    have hz : z=s := hit
    subst z
    exact ⟨le_rfl,le_rfl⟩

/-- The concrete counted step only increases the charge and the number of
field cells touched so far. -/
theorem counted_step_resources {F : Type*} [Field F] [Fintype F] (code : RandomFieldRAM.Program)
    (s z : FieldRAM.State F × ℕ) (hit : z ∈ (countedRandomStep code s).support) :
    s.1.fieldSpace ≤ z.1.fieldSpace ∧ totalFieldOperations s ≤ totalFieldOperations z := by
  classical
  unfold countedRandomStep at hit
  rw [PMF.support_map] at hit
  obtain ⟨v, hv, rfl⟩ := hit
  obtain ⟨space, ops⟩ := random_step_resources code s.1 v hv
  refine ⟨space, Nat.add_le_add ops ?_⟩
  split
  · split
    · exact Nat.le_succ _
    · exact le_rfl
  · exact le_rfl

private theorem continue_succ {F : Type*} [Field F] [Fintype F] (code : RandomFieldRAM.Program)
    (s : FieldRAM.State F × ℕ) (fuel : ℕ) :
    continueCountedKernel code (fuel+1) s =
      (continueCountedKernel code fuel s).bind (countedRandomStep code) := by
  unfold continueCountedKernel
  exact Function.iterate_succ_apply' _ _ _

private theorem continue_add {F : Type*} [Field F] [Fintype F] (code : RandomFieldRAM.Program)
    (s : FieldRAM.State F × ℕ) (fuel rest : ℕ) :
    continueCountedKernel code (fuel+rest) s =
      (continueCountedKernel code fuel s).bind (continueCountedKernel code rest) := by
  induction rest with
  | zero => exact (PMF.bind_pure _).symm
  | succ k ih =>
    rw [Nat.add_succ, continue_succ, ih, PMF.bind_bind]
    congr 1
    funext z
    rw [continue_succ]

/-- Every member of a finite continuation's support has resource counters
above those at its starting state. -/
theorem continuation_resources {F : Type*} [Field F] [Fintype F] (code : RandomFieldRAM.Program)
    (s z : FieldRAM.State F × ℕ) (fuel : ℕ)
    (hit : z ∈ (continueCountedKernel code fuel s).support) :
    s.1.fieldSpace ≤ z.1.fieldSpace ∧ totalFieldOperations s ≤ totalFieldOperations z := by
  induction fuel generalizing z with
  | zero =>
    simp [continueCountedKernel] at hit
    subst z
    exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    rw [continue_succ, PMF.mem_support_bind_iff] at hit
    obtain ⟨v, hv, hz⟩ := hit
    obtain ⟨space, cost⟩ := ih v hv
    obtain ⟨nextSpace, nextCost⟩ := counted_step_resources code v z hz
    exact ⟨space.trans nextSpace, cost.trans nextCost⟩

/-- A verified deterministic endpoint bounds every reachable partial
prefix of the same trial, both in charged operations and in field space. -/
theorem prefix_resources_le_endpoint {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s z final : FieldRAM.State F × ℕ)
    (ticks whole : ℕ) (le : ticks ≤ whole)
    (hit : z ∈ (continueCountedKernel code ticks s).support)
    (finish : continueCountedKernel code whole s = PMF.pure final) :
    z.1.fieldSpace ≤ final.1.fieldSpace ∧ totalFieldOperations z ≤ totalFieldOperations final := by
  classical
  rw [show whole = ticks+(whole-ticks) by omega, continue_add] at finish
  obtain ⟨w, hw⟩ := (continueCountedKernel code (whole-ticks) z).support_nonempty
  have finalHit : w ∈ (PMF.pure final).support := by
    rw [← finish, PMF.mem_support_bind_iff]
    exact ⟨z, hit, hw⟩
  have eq : w = final := by simpa using finalHit
  subst w
  exact continuation_resources code z final _ hw

end ANTLocal.Ch20.Proposal.TrialAccounting
end


@[expose] public section
namespace ANTLocal.Ch20.Proposal.TrialAccounting

open ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.Proposal.RejectionLoop
open scoped ENNReal BigOperators

variable {F A : Type*} [Field F] [Fintype F]
variable {code : RandomFieldRAM.Program} {draw : PMF A} {accept : A → Bool}

/-- End-of-trial bounds use the real cumulative operations and peak-space
fields. Accepted endpoints absorb every further machine step. -/
structure ResourceTrace (T : TrialTrace (countedRandomStep (F := F) code) draw accept)
    (trialBudget space : ℕ) : Prop where
  finish : ∀ s, T.Ready s → ∀ a ∈ draw.support,
    totalFieldOperations (T.finishState s a) ≤ totalFieldOperations s+trialBudget ∧
      (T.finishState s a).1.fieldSpace ≤ space
  absorbed : ∀ s, T.Ready s → ∀ a, accept a=true →
    countedRandomStep (F := F) code (T.finishState s a)=PMF.pure (T.finishState s a)

variable {T : TrialTrace (countedRandomStep (F := F) code) draw accept} {B W : ℕ}

private theorem runPrefix_ge {s z : FieldRAM.State F × ℕ} {n : ℕ}
    (hit : z ∈ (runPrefix (countedRandomStep (F := F) code) n s).support) :
    s.1.fieldSpace ≤ z.1.fieldSpace ∧ totalFieldOperations s ≤ totalFieldOperations z :=
  continuation_resources code s z n hit

private theorem prefix_extends {s z : FieldRAM.State F × ℕ} {n endTime : ℕ}
    (le : n≤endTime) (hit : z ∈ (runPrefix (countedRandomStep (F := F) code) n s).support) :
    ∃ y ∈ (runPrefix (countedRandomStep (F := F) code) endTime s).support,
      z.1.fieldSpace ≤ y.1.fieldSpace ∧ totalFieldOperations z ≤ totalFieldOperations y := by
  obtain ⟨y,hy⟩ := (runPrefix (countedRandomStep (F := F) code) (endTime-n) z).support_nonempty
  refine ⟨y,?_,runPrefix_ge hy⟩
  rw [show endTime=n+(endTime-n) by omega,prefix_add,PMF.mem_support_bind_iff]
  exact ⟨z,hit,hy⟩

private theorem ResourceTrace.sample_bounded (H : ResourceTrace T B W)
    {s z : FieldRAM.State F × ℕ} (ready : T.Ready s) {n : ℕ} (le : n ≤ T.sampleFuel)
    (hit : z ∈ (runPrefix (countedRandomStep (F := F) code) n s).support) :
    totalFieldOperations z ≤ totalFieldOperations s+B ∧ z.1.fieldSpace ≤ W := by
  obtain ⟨sample, hs, upperS, upperC⟩ := prefix_extends le hit
  rw [T.sampleLaw s ready, PMF.support_map] at hs
  obtain ⟨a,ha,rfl⟩ := hs
  have final : T.finishState s a ∈
      (runPrefix (countedRandomStep (F := F) code) (T.tailFuel s a) (T.sampleState s a)).support := by
    rw [T.tailLaw s ready a]
    simp
  obtain ⟨endS,endC⟩ := runPrefix_ge final
  obtain ⟨bound,space⟩ := H.finish s ready a ha
  exact ⟨upperC.trans (endC.trans bound),upperS.trans (endS.trans space)⟩

private theorem ResourceTrace.tail_bounded (H : ResourceTrace T B W)
    {s z : FieldRAM.State F × ℕ} (ready : T.Ready s) {a : A} (ha : a ∈ draw.support)
    {n : ℕ} (le : n ≤ T.tailFuel s a)
    (hit : z ∈ (runPrefix (countedRandomStep (F := F) code) n (T.sampleState s a)).support) :
    totalFieldOperations z ≤ totalFieldOperations s+B ∧ z.1.fieldSpace ≤ W := by
  obtain ⟨endS,endC⟩ := prefix_resources_le_endpoint code (T.sampleState s a) z
    (T.finishState s a) n (T.tailFuel s a) le hit (T.tailLaw s ready a)
  obtain ⟨bound,space⟩ := H.finish s ready a ha
  exact ⟨endC.trans bound,endS.trans space⟩

/-- Sum of survival weights over the first n possible trial starts. -/
noncomputable def partialSurvival (r : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, r^i

private theorem partial_succ (r : ℝ≥0∞) (n : ℕ) :
    partialSurvival r (n+1) = 1+r*partialSurvival r n := by
  unfold partialSurvival
  rw [Finset.sum_range_succ',pow_zero,Finset.mul_sum,add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun i _ ↦ pow_succ' r i)

private theorem partial_mono (r : ℝ≥0∞) : Monotone (partialSurvival r) := by
  intro m n h
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
  intro _ _ _
  exact bot_le

private theorem restart_mean {D : Type*} (p : PMF D) (accepts : D→Bool) (base rest : ℝ≥0∞) :
    mean p (fun a ↦ base + if accepts a=false then rest else 0) =
      base+rejectionMass p accepts*rest := by
  classical
  rw [mean_add,mean_const]
  congr 1
  unfold mean rejectionMass
  rw [PMF.toOuterMeasure_apply,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro a
  by_cases e : accepts a=false <;> simp [e,Set.indicator_apply]

private theorem mean_budget {S : Type*} (p : PMF S) (c : S → ℕ) (bound : ℕ)
    (each : ∀ z ∈ p.support, c z≤bound) :
    mean p (fun z ↦ (c z:ℝ≥0∞)) ≤ (bound:ℝ≥0∞) := by
  rw [← mean_const p (bound:ℝ≥0∞)]
  apply mean_mono_support
  intro z hz
  exact_mod_cast each z hz

set_option maxHeartbeats 950000 in
/-- Every actual fuel prefix pays for at most the truncated survival sum of
trial starts, and its observed peak space stays under the single-trial cap.
The rejection time may vary with the coefficient word. -/
theorem ResourceTrace.finite_prefix (H : ResourceTrace T B W)
    (n : ℕ) (s : FieldRAM.State F × ℕ) (ready : T.Ready s) :
    let r := rejectionMass draw accept
    let law := runPrefix (countedRandomStep (F := F) code) n s
    mean law (fun z ↦ (totalFieldOperations z : ℝ≥0∞)) ≤
      (totalFieldOperations s : ℝ≥0∞)+(B:ℝ≥0∞)*partialSurvival r n ∧
    ∀ z ∈ law.support, z.1.fieldSpace ≤ W := by
  classical
  let r := rejectionMass draw accept
  let estimate (s : FieldRAM.State F × ℕ) (n : ℕ) :=
    (totalFieldOperations s : ℝ≥0∞)+(B:ℝ≥0∞)*partialSurvival r n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    change mean (runPrefix (countedRandomStep (F := F) code) n s)
      (fun z ↦ (totalFieldOperations z:ℝ≥0∞)) ≤ estimate s n ∧ _
    cases n with
    | zero =>
      refine ⟨?_,fun z hz ↦ (H.sample_bounded ready (Nat.zero_le _) hz).2⟩
      simp [estimate,partialSurvival,prefix_zero,mean_pure]
    | succ k =>
      let head : ℝ≥0∞ := (totalFieldOperations s:ℝ≥0∞)+(B:ℝ≥0∞)
      let restBound := (B:ℝ≥0∞)*partialSurvival r k
      have room : head ≤ estimate s (k+1) := by
        dsimp [estimate,head]
        rw [partial_succ,mul_add,mul_one,← add_assoc]
        exact le_self_add
      by_cases early : k+1 < T.sampleFuel
      · refine ⟨?_,fun z hz ↦ (H.sample_bounded ready early.le hz).2⟩
        apply le_trans _ room
        simpa only [head, Nat.cast_add] using mean_budget (runPrefix (countedRandomStep (F := F) code) (k+1) s)
          totalFieldOperations (totalFieldOperations s+B) fun z hz ↦ (H.sample_bounded ready early.le hz).1
      · let left := k+1-T.sampleFuel
        have split : k+1=T.sampleFuel+left := by dsimp [left]; omega
        have law : runPrefix (countedRandomStep (F := F) code) (k+1) s =
            draw.bind (fun a ↦ runPrefix (countedRandomStep (F := F) code) left (T.sampleState s a)) := by
          rw [split,T.prefix_bind_sampling ready]
        rw [law]
        have each (a : A) (ha : a ∈ draw.support) :
            let branch := runPrefix (countedRandomStep (F := F) code) left (T.sampleState s a)
            mean branch (fun z ↦ (totalFieldOperations z:ℝ≥0∞)) ≤
              head+(if accept a=false then restBound else 0) ∧
            ∀ z ∈ branch.support, z.1.fieldSpace ≤ W := by
          by_cases first : left < T.tailFuel s a
          · refine ⟨?_,fun z hz ↦ (H.tail_bounded ready ha first.le hz).2⟩
            apply le_trans _ le_self_add
            simpa only [head,Nat.cast_add] using
              mean_budget (runPrefix (countedRandomStep (F := F) code) left (T.sampleState s a))
                totalFieldOperations (totalFieldOperations s+B)
                (fun z hz ↦ (H.tail_bounded ready ha first.le hz).1)
          · let more := left-T.tailFuel s a
            have time : left=T.tailFuel s a+more := by dsimp [more]; omega
            dsimp only
            rw [time,T.prefix_after_tail ready]
            obtain ⟨used,space⟩ := H.finish s ready a ha
            have limit : (totalFieldOperations (T.finishState s a):ℝ≥0∞) ≤ head := by
              dsimp [head]
              exact_mod_cast used
            cases h : accept a
            · have smaller : more < k+1 := by
                have positive := T.samplePos
                dsimp [more,left]; omega
              obtain ⟨recBound,recSpace⟩ := ih more smaller _ (T.restart s ready a h)
              refine ⟨?_, recSpace⟩
              apply recBound.trans
              change (totalFieldOperations (T.finishState s a):ℝ≥0∞)+(B:ℝ≥0∞)*
                partialSurvival r more ≤ head+restBound
              exact add_le_add limit (mul_le_mul_left' (partial_mono r (by omega : more≤k)) _)
            · rw [prefix_absorb _ _ _ (H.absorbed s ready a h),mean_pure]
              constructor
              · simpa [h] using limit
              · intro z hz
                have eq : z = T.finishState s a := by simpa using hz
                simpa only [eq] using space
        refine ⟨?_, ?_⟩
        · rw [mean_bind]
          have total := mean_mono_support draw (fun a ha ↦ (each a ha).1)
          apply total.trans
          rw [restart_mean]
          dsimp [estimate,head,restBound,r]
          rw [partial_succ,mul_add,mul_one]
          exact le_of_eq (by ac_rfl)
        · intro z hz
          obtain ⟨a,ha,finish⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
          exact (each a ha).2 z finish

private theorem counted_from_initial (code : RandomFieldRAM.Program) (input : FieldRAM.Input F) (n : ℕ) :
    runPrefix (countedRandomStep (F := F) code) n (FieldRAM.initial input,0) = countedRandomRun code input n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [prefix_succ,ih,countedRandomRun]

/-- The actual sampler's counted expectation and uncounted workspace follow
from its regenerative trial and the known geometric survival mean. -/
theorem ResourceTrace.expected_and_space (H : ResourceTrace T B W)
    (input : FieldRAM.Input F) (ready : T.Ready (FieldRAM.initial input,0))
    (K : ℝ≥0∞) (meanSurvival : (∑' k : ℕ, (rejectionMass draw accept)^k) ≤ K) :
    CountedRandomFieldRAM.expectedOperations code input ≤ (B:ℝ≥0∞)*K ∧
      RandomFieldRAM.expectedFieldOps code input ≤ (B:ℝ≥0∞)*K ∧
      ∀ n z, z ∈ (RandomFieldRAM.run code input n).support → z.fieldSpace ≤ W := by
  have counted : CountedRandomFieldRAM.expectedOperations code input ≤ (B:ℝ≥0∞)*K := by
    unfold CountedRandomFieldRAM.expectedOperations
    apply iSup_le
    intro n
    obtain ⟨cost,_⟩ := H.finite_prefix n _ ready
    rw [counted_from_initial] at cost
    change mean (countedRandomRun code input n) (fun z ↦ (totalFieldOperations z:ℝ≥0∞)) ≤ _
    refine cost.trans ?_
    simp only [FieldRAM.initial,totalFieldOperations,Nat.add_zero,Nat.cast_zero,zero_add]
    exact mul_le_mul_left' ((ENNReal.sum_le_tsum (Finset.range n)).trans meanSurvival) _
  refine ⟨counted,(expectedFieldOps_le_counted code input).trans counted,?_⟩
  intro n z hz
  rw [← erase_counted_run code input n,PMF.support_map] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  rw [← counted_from_initial code input n] at hw
  exact (H.finite_prefix n _ ready).2 w hw

end ANTLocal.Ch20.Proposal.TrialAccounting
end


@[expose] public section
namespace ANTLocal.Ch20.Proposal.TrialAccounting

open ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.Proposal.RejectionLoop
open scoped ENNReal

private theorem budget_mul (d q : ℕ) (hd : 1 ≤ d) (hq : 0 < q) :
    (d+25*d^3*Nat.size q)*(2*d) ≤ 52*d^4*Nat.size q := by
  have size : 1 ≤ Nat.size q := Nat.size_pos.mpr hq
  have sq : d ≤ d*d := by simpa using Nat.mul_le_mul_left d hd
  have cube : d ≤ d^3 := by
    rw [pow_succ,pow_two]
    exact sq.trans (by simpa using Nat.mul_le_mul_left (d*d) hd)
  have spare : d ≤ d^3*Nat.size q :=
    cube.trans (by simpa using Nat.mul_le_mul_left (d^3) size)
  have one : d+25*d^3*Nat.size q ≤ 26*d^3*Nat.size q := by
    simp only [Nat.mul_assoc]
    omega
  calc
    (d+25*d^3*Nat.size q)*(2*d) ≤ (26*d^3*Nat.size q)*(2*d) :=
      Nat.mul_le_mul_right _ one
    _ = 52*d^4*Nat.size q := by ring

/-- Geometric rejection gives the book-scale expected charge and linear
workspace bound for the concrete step distribution. The charge includes
each random field draw. -/
theorem ResourceTrace.ipt_expected_and_space {F A : Type*} [Field F] [Fintype F]
    {code : RandomFieldRAM.Program} {draw : PMF A} {accept : A → Bool} {d : ℕ}
    {T : TrialTrace (countedRandomStep (F := F) code) draw accept}
    (H : ResourceTrace T (d+25*d^3*Nat.size (Fintype.card F)) (12*d+4))
    (hd : 1 ≤ d)
    (rejection : rejectionMass draw accept = candidateAcceptance F d false)
    (input : FieldRAM.Input F) (ready : T.Ready (FieldRAM.initial input,0)) :
    let bound : ℕ := 52*d^4*Nat.size (Fintype.card F)
    CountedRandomFieldRAM.expectedOperations code input ≤ bound ∧
      RandomFieldRAM.expectedFieldOps code input ≤ bound ∧
      ∀ n z, z ∈ (RandomFieldRAM.run code input n).support → z.fieldSpace ≤ 12*d+4 := by
  have survival : (∑' k : ℕ, (rejectionMass draw accept)^k) ≤ 2*d := by
    rw [rejection]
    simpa only [missedTrials_probability] using (expected_proposals_eq_and_le F d hd).2
  obtain ⟨counted,ordinary,space⟩ := H.expected_and_space input ready _ survival
  have capped : ((d+25*d^3*Nat.size (Fintype.card F) : ℕ) : ℝ≥0∞)*(2*d) ≤
      ((52*d^4*Nat.size (Fintype.card F) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast budget_mul d (Fintype.card F) hd Fintype.card_pos
  exact ⟨counted.trans capped,ordinary.trans capped,space⟩

end ANTLocal.Ch20.Proposal.TrialAccounting
end


@[expose] public section
namespace ANTLocal.Ch20.Proposal.TrialAccounting

open ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.Proposal.RejectionLoop
open scoped ENNReal

variable {F A : Type*} [Field F] [Fintype F]
variable {code : RandomFieldRAM.Program} {draw : PMF A} {accept : A → Bool}
variable {T : TrialTrace (countedRandomStep (F := F) code) draw accept} {B W : ℕ}

/-- A deterministic startup may run before the first trial. Its actual
endpoint charge is included, and its partial prefixes are bounded as well. -/
theorem ResourceTrace.expected_and_space_after_entry (H : ResourceTrace T B W)
    (input : FieldRAM.Input F) (entry : ℕ)
    (s : FieldRAM.State F × ℕ) (ready : T.Ready s)
    (enter : countedRandomRun code input entry = PMF.pure s)
    (K : ℝ≥0∞) (meanSurvival : (∑' k : ℕ, (rejectionMass draw accept)^k) ≤ K) :
    let cap := (totalFieldOperations s : ℝ≥0∞)+(B:ℝ≥0∞)*K
    CountedRandomFieldRAM.expectedOperations code input ≤ cap ∧
      RandomFieldRAM.expectedFieldOps code input ≤ cap ∧
      ∀ n z, z ∈ (RandomFieldRAM.run code input n).support → z.fieldSpace ≤ W := by
  let cap := (totalFieldOperations s : ℝ≥0∞)+(B:ℝ≥0∞)*K
  have endSpace : s.1.fieldSpace ≤ W := by
    have h := (H.finite_prefix 0 s ready).2 s
    rw [prefix_zero] at h
    exact h (by simp)
  have started : runPrefix (countedRandomStep code) entry (FieldRAM.initial input,0) =
      PMF.pure s := by rwa [counted_from_initial]
  have late (n : ℕ) (hn : entry≤n) :
      countedRandomRun code input n = runPrefix (countedRandomStep code) (n-entry) s := by
    rw [← counted_from_initial]
    calc
      _ = runPrefix (countedRandomStep code) (entry+(n-entry)) (FieldRAM.initial input,0) :=
        congrArg (fun k ↦ runPrefix (countedRandomStep code) k (FieldRAM.initial input,0))
          (by omega)
      _ = _ := by rw [prefix_add,started,PMF.pure_bind]
  have early (n : ℕ) (hn : n≤entry) (z : FieldRAM.State F × ℕ)
      (hz : z ∈ (countedRandomRun code input n).support) :
      z.1.fieldSpace ≤ s.1.fieldSpace ∧ totalFieldOperations z ≤ totalFieldOperations s := by
    rw [← counted_from_initial] at hz
    exact prefix_resources_le_endpoint code (FieldRAM.initial input,0) z s n entry hn hz started
  have cost : CountedRandomFieldRAM.expectedOperations code input ≤ cap := by
    unfold CountedRandomFieldRAM.expectedOperations
    apply iSup_le
    intro n
    change mean (countedRandomRun code input n) (fun z ↦ (totalFieldOperations z:ℝ≥0∞)) ≤ cap
    by_cases hn : entry≤n
    · rw [late n hn]
      refine ((H.finite_prefix (n-entry) s ready).1).trans ?_
      dsimp [cap]
      apply add_le_add_right
      exact mul_le_mul_right ((ENNReal.sum_le_tsum (Finset.range (n-entry))).trans meanSurvival) _
    · refine (mean_budget (countedRandomRun code input n) totalFieldOperations
        (totalFieldOperations s) (fun z hz ↦ (early n (by omega) z hz).2)).trans le_self_add
  refine ⟨cost,(expectedFieldOps_le_counted code input).trans cost,?_⟩
  intro n z hz
  rw [← erase_counted_run code input n,PMF.support_map] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  by_cases hn : entry≤n
  · rw [late n hn] at hw
    exact (H.finite_prefix (n-entry) s ready).2 w hw
  · exact (early n (by omega) w hw).1.trans endSpace

/-- Book-scale cost and workspace for a sampler whose initialization
uses only natural-register instructions. -/
theorem ResourceTrace.ipt_expected_and_space_after_entry {d : ℕ}
    (H : ResourceTrace T (d+25*d^3*Nat.size (Fintype.card F)) (12*d+4))
    (hd : 1 ≤ d)
    (rejection : rejectionMass draw accept = candidateAcceptance F d false)
    (input : FieldRAM.Input F) (entry : ℕ) (s : FieldRAM.State F × ℕ)
    (ready : T.Ready s) (enter : countedRandomRun code input entry = PMF.pure s)
    (free : totalFieldOperations s=0) :
    let bound : ℕ := 52*d^4*Nat.size (Fintype.card F)
    CountedRandomFieldRAM.expectedOperations code input ≤ bound ∧
      RandomFieldRAM.expectedFieldOps code input ≤ bound ∧
      ∀ n z, z ∈ (RandomFieldRAM.run code input n).support → z.fieldSpace ≤ 12*d+4 := by
  have survival : (∑' k : ℕ, (rejectionMass draw accept)^k) ≤ 2*d := by
    rw [rejection]
    simpa only [missedTrials_probability] using (expected_proposals_eq_and_le F d hd).2
  obtain ⟨counted,ordinary,space⟩ := H.expected_and_space_after_entry input entry s ready enter _ survival
  simp only [free,Nat.cast_zero,zero_add] at counted ordinary
  have capped : ((d+25*d^3*Nat.size (Fintype.card F) : ℕ) : ℝ≥0∞)*(2*d) ≤
      ((52*d^4*Nat.size (Fintype.card F) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast budget_mul d (Fintype.card F) hd Fintype.card_pos
  exact ⟨counted.trans capped,ordinary.trans capped,space⟩

end ANTLocal.Ch20.Proposal.TrialAccounting
end


@[expose] public section
namespace ANTLocal.Ch20.Proposal.TrialAccounting

open ANTLocal.Computation ANTLocal.Ch19 Polynomial
open ANTLocal.Ch20.Proposal.RejectionLoop
open scoped ENNReal

/-- The actual coefficient-word loop satisfies the existing generator contract
for its input degree. The same arithmetic bound is accepted as the contract's
workspace parameter, while the separate resource theorem gives linear space. -/
theorem generator_at_degree {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {code : RandomFieldRAM.Program} {accept : (Fin d → F) → Bool}
    {T : TrialTrace (countedRandomStep (F := F) code) (drawCoefficients F d) accept}
    (events : CountedTrialEvents T (wordOutput d))
    (resources : ResourceTrace T (d+25*d^3*Nat.size (Fintype.card F)) (12*d+4))
    (hd : 0 < d)
    (verdict : ∀ a, accept a=true ↔ Irreducible (monicProposal a))
    (entry : ℕ) (s : FieldRAM.State F × ℕ) (ready : T.Ready s)
    (enter : countedRandomRun code (⟨[d,Fintype.card F],[]⟩ : FieldRAM.Input F) entry = PMF.pure s)
    (free : totalFieldOperations s=0) :
    let I : FieldRAM.Input F := ⟨[d,Fintype.card F],[]⟩
    let bound : ℕ := 52*d^4*Nat.size (Fintype.card F)
    (RandomFieldRAM.LasVegasWithin code I
      (fun out ↦ ∃ f : F[X], f.Monic ∧ Irreducible f ∧ f.natDegree=d ∧ canonicalPolynomialOutput out f)
      bound bound ∧
      ∀ f : F[X], f.Monic → Irreducible f → f.natDegree=d →
        RandomFieldRAM.outputProbability code I ⟨[],polynomialCoefficients f⟩ =
          1/(Nat.card {g : F[X] // g.Monic ∧ Irreducible g ∧ g.natDegree=d} : ℝ≥0∞)) ∧
      CountedRandomFieldRAM.expectedOperations code I ≤ bound := by
  let I : FieldRAM.Input F := ⟨[d,Fintype.card F],[]⟩
  let bound : ℕ := 52*d^4*Nat.size (Fintype.card F)
  obtain ⟨charged,ordinary,space⟩ := resources.ipt_expected_and_space_after_entry hd
    (wordRejectMass d accept verdict) I entry s ready enter free
  have largeSpace : 12*d+4 ≤ bound := by
    have power : d≤d^4 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hd (show 1≤4 by decide)
    have size : 1≤Nat.size (Fintype.card F) := Nat.size_pos.mpr Fintype.card_pos
    have base : d≤d^4*Nat.size (Fintype.card F) :=
      power.trans (by simpa using Nat.mul_le_mul_left (d^4) size)
    dsimp [bound]
    rw [Nat.mul_assoc]
    omega
  have memory (n : ℕ) (z : FieldRAM.State F × ℕ)
      (hz : z ∈ (countedRandomRun code I n).support) : z.1.fieldSpace ≤ I.fields.length+bound := by
    have seen : z.1 ∈ (RandomFieldRAM.run code I n).support := by
      rw [← erase_counted_run,PMF.support_map]
      exact ⟨z,hz,rfl⟩
    exact (space n z.1 seen).trans (largeSpace.trans (Nat.le_add_left _ _))
  obtain ⟨⟨correct,operations⟩,uniform⟩ :=
    events.word_lasVegas hd verdict I entry s ready enter bound bound ordinary charged memory
  exact ⟨⟨correct,uniform⟩,operations⟩

end ANTLocal.Ch20.Proposal.TrialAccounting
end


@[expose] public section
namespace ANTLocal.Ch20.Proposal.TrialAccounting

open ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.Proposal.RejectionLoop

variable {F A : Type*} [Field F] [Fintype F]
variable {code : RandomFieldRAM.Program} {draw : PMF A} {accept : A → Bool}

/-- The verified continuation after sampling, with the exact counted machine
state and the endpoint required by either branch. -/
structure TrialCompletion (ready : FieldRAM.State F × ℕ → Prop)
    (sample : FieldRAM.State F × ℕ → A → FieldRAM.State F × ℕ)
    (output : A → FieldRAM.Output F) (budget space : ℕ)
    (s : FieldRAM.State F × ℕ) (a : A) (fuel : ℕ) (finish : FieldRAM.State F × ℕ) : Prop where
  during : runPrefix (countedRandomStep code) fuel (sample s a) = PMF.pure finish
  charge : totalFieldOperations finish ≤ totalFieldOperations s + budget
  room : finish.1.fieldSpace ≤ space
  completed : accept a = true → finish.1.status = .done ∧ FieldRAM.readOutput finish.1 = output a
  restarted : accept a = false → ready finish

/-- Assemble the stochastic and resource certificates from an actual sampling
prefix and a verified deterministic continuation for each sample. -/
theorem trace_of_physical_trial
    (ready : FieldRAM.State F × ℕ → Prop) (sampleFuel : ℕ) (fuelPositive : 0 < sampleFuel)
    (sample : FieldRAM.State F × ℕ → A → FieldRAM.State F × ℕ)
    (output : A → FieldRAM.Output F) (budget space : ℕ)
    (sampleLaw : ∀ s, ready s →
      runPrefix (countedRandomStep code) sampleFuel s = draw.map (sample s))
    (readyRunning : ∀ s, ready s → s.1.status = .running)
    (sampleRunning : ∀ s, ready s → ∀ a, (sample s a).1.status = .running)
    (tail : ∀ s, ready s → ∀ a, ∃ k t,
      TrialCompletion (code := code) (accept := accept) ready sample output budget space s a k t) :
    ∃ T : TrialTrace (countedRandomStep (F := F) code) draw accept,
      T.Ready = ready ∧ CountedTrialEvents T output ∧ ResourceTrace T budget space := by
  classical
  let answer (s : FieldRAM.State F × ℕ) (a : A) :=
    if h : ready s then
      (Classical.choose (tail s h a), Classical.choose (Classical.choose_spec (tail s h a)))
    else (0,s)
  have answered (s : FieldRAM.State F × ℕ) (a : A) (h : ready s) :
      TrialCompletion (code := code) (accept := accept) ready sample output budget space
        s a (answer s a).1 (answer s a).2 := by
    simp only [answer,dif_pos h]
    exact Classical.choose_spec (Classical.choose_spec (tail s h a))
  let T : TrialTrace (countedRandomStep (F := F) code) draw accept :=
    { Ready := ready
      sampleFuel := sampleFuel
      samplePos := fuelPositive
      sampleState := sample
      tailFuel := fun s a => (answer s a).1
      finishState := fun s a => (answer s a).2
      sampleLaw := sampleLaw
      tailLaw := fun s h a => (answered s a h).during
      restart := fun s h a => (answered s a h).restarted }
  refine ⟨T,rfl,⟨readyRunning,sampleRunning,?_⟩,⟨?_,?_⟩⟩
  · exact fun s h a => (answered s a h).completed
  · intro s h a _
    exact ⟨(answered s a h).charge,(answered s a h).room⟩
  · intro s h a hab
    exact countedDone_absorb code _ ((answered s a h).completed hab).1

end ANTLocal.Ch20.Proposal.TrialAccounting
end


@[expose] public section
namespace ANTLocal.Ch20.Proposal.RIP

open Polynomial ANTLocal.Computation ANTLocal.Ch19
open scoped ENNReal

/-- A trial reads its degree from register 60 and samples the first `d`
coefficients at their actual addresses. The leading coefficient is set to one. -/
def sampleCode (entry : ℕ) : RandomFieldRAM.Program :=
  [.deterministic (.natConst 63 1), .deterministic (.natConst 64 0),
   .deterministic (.branchNatLt 64 60 (entry+3) (entry+6)), .uniform 64,
   .deterministic (.natAdd 64 64 63), .deterministic (.jump (entry+2)),
   .deterministic (.fieldConst 64 1)]

/-- Run exactly `n` counted machine instructions from a distribution of states. -/
noncomputable def advance {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (n : ℕ) (p : PMF (FieldRAM.State F × ℕ)) :
    PMF (FieldRAM.State F × ℕ) :=
  (fun law => law.bind (countedRandomStep code))^[n] p

@[simp] theorem advance_zero {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (p : PMF (FieldRAM.State F × ℕ)) : advance code 0 p = p := rfl

theorem advance_succ {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (n : ℕ) (p : PMF (FieldRAM.State F × ℕ)) :
    advance code (n+1) p = (advance code n p).bind (countedRandomStep code) := by
  rw [advance, Function.iterate_succ_apply']; rfl

theorem advance_add {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (n m : ℕ) (p : PMF (FieldRAM.State F × ℕ)) :
    advance code (n+m) p = advance code m (advance code n p) := by
  rw [Nat.add_comm n m, advance, Function.iterate_add_apply]; rfl

theorem advance_bind {F : Type*} [Field F] [Fintype F] {α : Type*}
    (code : RandomFieldRAM.Program) (n : ℕ) (p : PMF α) (f : α → PMF (FieldRAM.State F × ℕ)) :
    advance code n (p.bind f) = p.bind (fun x => advance code n (f x)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [advance_succ, ih, PMF.bind_bind]

private theorem deterministic_fetch {code : RandomFieldRAM.Program} {i : ℕ} {op : FieldRAM.Instr}
    (h : code[i]? = some (.deterministic op)) : (RandomFieldRAM.deterministicCode code)[i]? = some op := by
  simp [RandomFieldRAM.deterministicCode, List.getElem?_map, h]

theorem counted_deterministic {F : Type*} [Field F] [Fintype F]
    {code : RandomFieldRAM.Program} {s : FieldRAM.State F} {n : ℕ} {op : FieldRAM.Instr}
    (live : s.status = .running) (fetch : code[s.pc]? = some (.deterministic op)) :
    countedRandomStep code (s,n) = PMF.pure (FieldRAM.step (RandomFieldRAM.deterministicCode code) s,n) := by
  simp [countedRandomStep, RandomFieldRAM.step, live, fetch, PMF.pure_map]

def overwrite {F : Type*} {j : ℕ} (old : ℕ → F) (c : Fin j → F) (i : ℕ) : F :=
  if h : i<j then c ⟨i,h⟩ else old i

private theorem overwrite_snoc {F : Type*} {j : ℕ} (old : ℕ → F) (c : Fin j → F) (x : F) :
    Function.update (overwrite old c) j x = overwrite old (Fin.snoc c x) := by
  funext i
  rcases lt_trichotomy i j with lt | eq | gt
  · rw [Function.update_of_ne (by omega : i≠j)]
    simp only [overwrite, lt, dif_pos, show i<j+1 by omega]
    exact (Fin.snoc_castSucc (α := fun _ : Fin (j+1) => F) x c (⟨i,lt⟩ : Fin j)).symm
  · subst i
    rw [Function.update_self]
    unfold overwrite
    rw [dif_pos (by omega)]
    exact (Fin.snoc_last (α := fun _ : Fin (j+1) => F) (p := c) x).symm
  · simp [overwrite, Function.update_of_ne (by omega : i≠j), show ¬i<j by omega,
      show ¬i<j+1 by omega]

def atSample {F : Type*} {j : ℕ} (s : FieldRAM.State F) (entry : ℕ)
    (c : Fin j → F) : FieldRAM.State F :=
  { s with
    pc := entry + 2
    naturals := Function.update (Function.update s.naturals 63 1) 64 j
    fields := overwrite s.fields c
    fieldSpace := max s.fieldSpace j }

private theorem sampleCycle {F : Type*} [Field F] [Fintype F] (code : RandomFieldRAM.Program)
    (s : FieldRAM.State F) (entry d j n : ℕ) (c : Fin j → F)
    (live : s.status = .running) (degree : s.naturals 60 = d) (hi : j<d)
    (fetch : ∀ i<7, code[entry+i]? = (sampleCode entry)[i]?) :
    advance code 4 (PMF.pure (atSample s entry c,n)) =
      (PMF.uniformOfFintype F).map (fun x => (atSample s entry (Fin.snoc c x), n+1)) := by
  let a := {(atSample s entry c) with pc := entry+3}
  let b (x : F) := FieldRAM.nextField a j x [] 0
  let e (x : F) := {(atSample s entry (Fin.snoc c x)) with pc := entry+5}
  have h2 : code[entry+2]? = some (.deterministic (.branchNatLt 64 60 (entry+3) (entry+6))) := fetch 2 (by decide)
  have h3 : code[entry+3]? = some (.uniform 64) := fetch 3 (by decide)
  have h4 : code[entry+4]? = some (.deterministic (.natAdd 64 64 63)) := fetch 4 (by decide)
  have h5 : code[entry+5]? = some (.deterministic (.jump (entry+2))) := fetch 5 (by decide)
  have enter : countedRandomStep code (atSample s entry c,n) = PMF.pure (a,n) := by
    rw [counted_deterministic (s := atSample s entry c) live h2]
    simp [a, atSample, FieldRAM.step, live, deterministic_fetch h2, degree, hi]
  have pick : countedRandomStep code (a,n) = (PMF.uniformOfFintype F).map (fun x => (b x,n+1)) := by
    simp [countedRandomStep, RandomFieldRAM.step, a, b, atSample, live, h3,
      PMF.map_comp, Function.comp_def]
  have inc (x : F) : countedRandomStep code (b x,n+1) = PMF.pure (e x,n+1) := by
    have pc : (b x).pc = entry+4 := by simp [b, a, FieldRAM.nextField, FieldRAM.touch]
    have fr : code[(b x).pc]? = some (.deterministic (.natAdd 64 64 63)) := by rwa [pc]
    rw [counted_deterministic (s := b x) live fr]
    simp [FieldRAM.step, live, pc, deterministic_fetch h4, b, a, e, atSample,
      FieldRAM.nextField, FieldRAM.touch, FieldRAM.nextNat, overwrite_snoc, max_assoc,
      Function.update_idem, max_eq_right (show j≤j+1 by omega), Nat.add_assoc]
  have jmp (x : F) : countedRandomStep code (e x,n+1) = PMF.pure (atSample s entry (Fin.snoc c x),n+1) := by
    rw [counted_deterministic (s := e x) live h5]
    simp [FieldRAM.step, live, deterministic_fetch h5, e, atSample]
  simp only [show (4:ℕ)=0+1+1+1+1 by decide, advance_succ, advance_zero,
    PMF.pure_bind, enter, pick, PMF.bind_map, PMF.bind_bind]
  have kin : countedRandomStep code ∘ (fun x => (b x,n+1)) = PMF.pure ∘ (fun x => (e x,n+1)) := funext inc
  rw [kin]
  simp only [Function.comp_apply, PMF.pure_bind, jmp]
  rw [← PMF.bind_pure_comp]
  rfl

/-- Exact state after the branch that detects a full coefficient vector and
writes its monic leading term. -/
def sampled {F : Type*} [Field F] {d : ℕ} (s : FieldRAM.State F) (entry : ℕ)
    (c : Fin d → F) : FieldRAM.State F :=
  { atSample s entry c with
    pc := entry + 7
    fields := Function.update (overwrite s.fields c) d 1
    fieldSpace := max s.fieldSpace (d + 1) }

private theorem sampleStart {F : Type*} [Field F] [Fintype F] (code : RandomFieldRAM.Program)
    (s : FieldRAM.State F) (entry n : ℕ) (pc : s.pc = entry) (live : s.status = .running)
    (fetch : ∀ i<7, code[entry+i]? = (sampleCode entry)[i]?) :
    advance code 2 (PMF.pure (s,n)) = PMF.pure (atSample s entry (fun i : Fin 0 => Fin.elim0 i),n) := by
  have f0 : code[entry]? = some (.deterministic (.natConst 63 1)) := by simpa [sampleCode] using fetch 0 (by decide)
  have f1 : code[entry+1]? = some (.deterministic (.natConst 64 0)) := fetch 1 (by decide)
  have k0 : code[s.pc]? = some (.deterministic (.natConst 63 1)) := pc ▸ f0
  let z := FieldRAM.nextNat s 63 1
  have step0 : (FieldRAM.step (RandomFieldRAM.deterministicCode code) s) = z := by
    simp [FieldRAM.step, live, deterministic_fetch k0, z]
  have k1 : code[z.pc]? = some (.deterministic (.natConst 64 0)) := by simpa [z, FieldRAM.nextNat, pc] using f1
  have step1 : (FieldRAM.step (RandomFieldRAM.deterministicCode code) z) =
      atSample s entry (fun i : Fin 0 => Fin.elim0 i) := by
    simp [FieldRAM.step, z, FieldRAM.nextNat, live, deterministic_fetch f1, atSample, pc, Nat.add_assoc]
    funext i
    simp [overwrite]
  simp only [show (2:ℕ)=0+1+1 by decide, advance_succ, advance_zero, PMF.pure_bind]
  rw [counted_deterministic live k0, step0, PMF.pure_bind, counted_deterministic (s := z) live k1, step1]

private theorem sampleLoop {F : Type*} [Field F] [Fintype F] (code : RandomFieldRAM.Program)
    (s : FieldRAM.State F) (entry d j n : ℕ) (pc : s.pc = entry) (live : s.status = .running)
    (degree : s.naturals 60 = d) (hj : j≤d)
    (fetch : ∀ i<7, code[entry+i]? = (sampleCode entry)[i]?) :
    advance code (2+4*j) (PMF.pure (s,n)) =
      (drawCoefficients F j).map (fun c => (atSample s entry c,n+j)) := by
  induction j with
  | zero => simpa [drawCoefficients, PMF.pure_map] using sampleStart code s entry n pc live fetch
  | succ j ih =>
    rw [show 2+4*(j+1)= (2+4*j)+4 by omega, advance_add, ih (by omega),
      ← PMF.bind_pure_comp, advance_bind, drawCoefficients, PMF.map_bind]
    congr 1
    funext c
    rw [Function.comp_apply, sampleCycle code s entry d j (n+j) c live degree (by omega) fetch,
      PMF.map_comp]
    rfl

private theorem sampleEnd {F : Type*} [Field F] [Fintype F] (code : RandomFieldRAM.Program)
    (s : FieldRAM.State F) (entry d n : ℕ) (c : Fin d → F)
    (live : s.status = .running) (degree : s.naturals 60 = d)
    (fetch : ∀ i<7, code[entry+i]? = (sampleCode entry)[i]?) :
    advance code 2 (PMF.pure (atSample s entry c,n)) = PMF.pure (sampled s entry c,n) := by
  let z := {(atSample s entry c) with pc := entry+6}
  have f2 : code[entry+2]? = some (.deterministic (.branchNatLt 64 60 (entry+3) (entry+6))) := fetch 2 (by decide)
  have f6 : code[entry+6]? = some (.deterministic (.fieldConst 64 1)) := fetch 6 (by decide)
  have p1 : FieldRAM.step (RandomFieldRAM.deterministicCode code) (atSample s entry c) = z := by
    simp [atSample, z, FieldRAM.step, live, deterministic_fetch f2, degree]
  have p2 : FieldRAM.step (RandomFieldRAM.deterministicCode code) z = sampled s entry c := by
    simp [z, sampled, atSample, FieldRAM.step, live, deterministic_fetch f6,
      FieldRAM.nextField, FieldRAM.touch, Nat.add_assoc, max_assoc, max_eq_right (show d≤d+1 by omega)]
  simp only [show (2:ℕ)=0+1+1 by decide, advance_succ, advance_zero, PMF.pure_bind]
  rw [counted_deterministic (s := atSample s entry c) live f2, p1, PMF.pure_bind, counted_deterministic (s := z) live f6, p2]

/-- The same finite block samples the next candidate after any prior trials.
The draw count is cumulative. Every low coefficient is overwritten. -/
theorem sampleCode_law {F : Type*} [Field F] [Fintype F] (code : RandomFieldRAM.Program)
    (s : FieldRAM.State F) (entry d n : ℕ) (pc : s.pc = entry) (live : s.status = .running)
    (degree : s.naturals 60 = d) (fetch : ∀ i<7, code[entry+i]? = (sampleCode entry)[i]?) :
    advance code (4*d+4) (PMF.pure (s,n)) =
      (drawCoefficients F d).map (fun c => (sampled s entry c,n+d)) := by
  rw [show 4*d+4 = (2+4*d)+2 by omega, advance_add,
    sampleLoop code s entry d d n pc live degree le_rfl fetch,
    ← PMF.bind_pure_comp, advance_bind]
  congr 1
  funext c
  exact sampleEnd code s entry d (n+d) c live degree fetch

/-- The proposal sampled in place is exactly the polynomial supplied to IPT. -/
theorem sampled_coeff {F : Type*} [Field F] {d : ℕ} (s : FieldRAM.State F) (entry : ℕ)
    (c : Fin d → F) (i : ℕ) (hi : i≤d) :
    (sampled s entry c).fields i = (monicProposal c).coeff i := by
  rcases lt_or_eq_of_le hi with small | eq
  · simp [sampled, overwrite, small, Function.update_of_ne (show i≠d by omega), monicProposal_coeff_low c small]
  · subst i
    simp [sampled, monicProposal_coeff_leading]

end ANTLocal.Ch20.Proposal.RIP
end



@[expose] public section
namespace ANTLocal.Ch20.Proposal.RIP

open ANTLocal.Computation ANTLocal.Ch19

/-- Straight-line assignments used to lay out the shared workspace. -/
inductive Assignment where
  | const (dst value : ℕ)
  | add (dst lhs rhs : ℕ)
  | sub (dst lhs rhs : ℕ)
  | mul (dst lhs rhs : ℕ)

def Assignment.instr : Assignment → RandomFieldRAM.Instr
  | .const d v => .deterministic (.natConst d v)
  | .add d a b => .deterministic (.natAdd d a b)
  | .sub d a b => .deterministic (.natSub d a b)
  | .mul d a b => .deterministic (.natMul d a b)

def Assignment.apply {F : Type*} (s : FieldRAM.State F) : Assignment → FieldRAM.State F
  | .const d v => FieldRAM.nextNat s d v
  | .add d a b => FieldRAM.nextNat s d (s.naturals a + s.naturals b)
  | .sub d a b => FieldRAM.nextNat s d (s.naturals a - s.naturals b)
  | .mul d a b => FieldRAM.nextNat s d (s.naturals a * s.naturals b)

def controls (assignments : List Assignment) : RandomFieldRAM.Program := assignments.map Assignment.instr

def afterControls {F : Type*} (s : FieldRAM.State F) (assignments : List Assignment) : FieldRAM.State F :=
  assignments.foldl Assignment.apply s

theorem afterControls_frame {F : Type*} (s : FieldRAM.State F) (xs : List Assignment) :
    let z := afterControls s xs
    z.pc = s.pc + xs.length ∧ z.status = s.status ∧ z.fields = s.fields ∧
      z.fieldOps = s.fieldOps ∧ z.fieldSpace = s.fieldSpace := by
  induction xs generalizing s with
  | nil => simp [afterControls]
  | cons a xs ih =>
    have out := ih (Assignment.apply s a)
    cases a <;> simpa [afterControls, Assignment.apply, FieldRAM.nextNat, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using out

private theorem assignment_step {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s : FieldRAM.State F) (a : Assignment) (draws : ℕ)
    (live : s.status = .running) (fetch : code[s.pc]? = some a.instr) :
    countedRandomStep code (s,draws) = PMF.pure (a.apply s,draws) := by
  cases a <;> simp only [Assignment.instr] at fetch <;>
    simp [countedRandomStep, RandomFieldRAM.step, FieldRAM.step, live, fetch,
      RandomFieldRAM.deterministicCode, List.getElem?_map, Assignment.apply, PMF.pure_map]

/-- Deterministic indexed control assignments execute from the current state
without changing the field memory, the arithmetic count or the draw count. -/
theorem controls_correct {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s : FieldRAM.State F) (xs : List Assignment) (draws : ℕ)
    (live : s.status = .running)
    (fetch : ∀ i < xs.length, code[s.pc+i]? = (controls xs)[i]?) :
    advance code xs.length (PMF.pure (s,draws)) = PMF.pure (afterControls s xs,draws) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    have f0 : code[s.pc]? = some a.instr := by simpa [controls] using fetch 0 (by simp)
    have pc : (a.apply s).pc=s.pc+1 := by cases a <;> rfl
    have run : (a.apply s).status=.running := by cases a <;> exact live
    have rest : ∀ j<xs.length, code[(a.apply s).pc+j]? = (controls xs)[j]? := by
      intro j hj
      simpa [pc, controls, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using fetch (j+1) (by simp;omega)
    rw [List.length_cons, Nat.add_comm xs.length 1, advance_add, show (1:ℕ)=0+1 by rfl,
      advance_succ, advance_zero, PMF.pure_bind, assignment_step code s a draws live f0, ih _ run rest]
    rfl

/-- Clear natural registers 0 through 59 before entering the standalone
layout used by the deterministic test. Saved values begin at register 60. -/
def resetRegs : List Assignment := (List.range 60).map (fun i => .const i 0)

private theorem zeroRegisters {F : Type*} (s : FieldRAM.State F) (xs : List ℕ) (i : ℕ) :
    (afterControls s (xs.map (fun j => .const j 0))).naturals i =
      if i∈xs then 0 else s.naturals i := by
  induction xs generalizing s with
  | nil => simp [afterControls]
  | cons j xs ih =>
    rw [List.map_cons]
    change (afterControls (FieldRAM.nextNat s j 0) (xs.map (fun j => .const j 0))).naturals i = _
    rw [ih]
    by_cases h : i∈xs
    · simp [h]
    · by_cases e : i=j
      · subst i; simp [FieldRAM.nextNat, h]
      · simp [FieldRAM.nextNat, h, e, Function.update_of_ne e]

theorem resetRegs_correct {F : Type*} (s : FieldRAM.State F) (i : ℕ) :
    (afterControls s resetRegs).naturals i = if i<60 then 0 else s.naturals i := by
  simpa [resetRegs] using zeroRegisters s (List.range 60) i

end ANTLocal.Ch20.Proposal.RIP
end



@[expose] public section
namespace ANTLocal.Ch20.Proposal.RIP

open ANTLocal.Computation ANTLocal.Ch19

/-- Independent field buffers. Registers 67/68 carry destination/source,
69 carries the remaining length, and registers 62/63 contain zero/one. -/
def bufferCode (entry : ℕ) (copy : Bool) : RandomFieldRAM.Program :=
  [.deterministic (.branchNatEq 69 62 (entry+6) (entry+1)),
   .deterministic (if copy then .fieldMove 67 68 else .fieldConst 67 0),
   .deterministic (.natAdd 67 67 63), .deterministic (.natAdd 68 68 63),
   .deterministic (.natSub 69 69 63), .deterministic (.jump entry)]

theorem advance_literal {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s z : FieldRAM.State F) (draws n : ℕ) {op : FieldRAM.Instr}
    (live : s.status = .running) (fetch : code[s.pc]? = some (.deterministic op))
    (action : FieldRAM.step (RandomFieldRAM.deterministicCode code) s = z) :
    advance code (1+n) (PMF.pure (s,draws)) = advance code n (PMF.pure (z,draws)) := by
  rw [advance_add, show (1:ℕ)=0+1 by rfl, advance_succ, advance_zero, PMF.pure_bind,
    counted_deterministic live fetch, action]

private theorem getDet {code : RandomFieldRAM.Program} {pc : ℕ} {op : FieldRAM.Instr}
    (h : code[pc]? = some (.deterministic op)) :
    (RandomFieldRAM.deterministicCode code)[pc]? = some op := by
  simp [RandomFieldRAM.deterministicCode, List.getElem?_map, h]

/-- Destination, source and count at the entry of the buffer loop. -/
structure BufferEntry {F : Type*} (s : FieldRAM.State F) (entry dst src left : ℕ) : Prop where
  pc : s.pc = entry
  live : s.status = .running
  dst : s.naturals 67 = dst
  src : s.naturals 68 = src
  left : s.naturals 69 = left
  zero : s.naturals 62 = 0
  one : s.naturals 63 = 1

private def nextLoop {F : Type*} [Field F] (s : FieldRAM.State F) (copy : Bool)
    (dst src left : ℕ) : FieldRAM.State F :=
  { s with
    naturals := Function.update (Function.update (Function.update s.naturals 67 (dst+1)) 68 (src+1)) 69 left
    fields := Function.update s.fields dst (if copy then s.fields src else 0)
    fieldSpace := max s.fieldSpace (if copy then max (dst+1) (src+1) else dst+1) }

-- Unroll one six-instruction pass, keeping the values of indirect registers explicit.
set_option maxHeartbeats 1800000 in
private theorem bufferOnce {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s : FieldRAM.State F) (entry dst src left draws : ℕ) (copy : Bool)
    (ready : BufferEntry s entry dst src (left+1))
    (fetch : ∀ i < 6, code[entry+i]? = (bufferCode entry copy)[i]?) :
    advance code 6 (PMF.pure (s,draws)) = PMF.pure (nextLoop s copy dst src left,draws) := by
  have f0 : code[entry]? = some (.deterministic (.branchNatEq 69 62 (entry+6) (entry+1))) := by
    simpa [bufferCode] using fetch 0 (by decide)
  have f1 : code[entry+1]? = some (.deterministic (if copy then .fieldMove 67 68 else .fieldConst 67 0)) :=
    fetch 1 (by decide)
  have f2 : code[entry+2]? = some (.deterministic (.natAdd 67 67 63)) := fetch 2 (by decide)
  have f3 : code[entry+3]? = some (.deterministic (.natAdd 68 68 63)) := fetch 3 (by decide)
  have f4 : code[entry+4]? = some (.deterministic (.natSub 69 69 63)) := fetch 4 (by decide)
  have f5 : code[entry+5]? = some (.deterministic (.jump entry)) := fetch 5 (by decide)
  obtain ⟨pc,live,r67,r68,r69,r62,r63⟩ := ready
  have branch : left+1 ≠ 0 := by omega
  cases copy <;>
    simp [advance_succ, show (6:ℕ)=0+1+1+1+1+1+1 by decide, PMF.pure_bind,
      countedRandomStep, RandomFieldRAM.step, FieldRAM.step, FieldRAM.nextNat,
      FieldRAM.nextField, FieldRAM.touch, nextLoop, pc, live, r67, r68, r69, r62, r63, branch,
      f0, f1, f2, f3, f4, f5, getDet f0, getDet f1, getDet f2, getDet f3, getDet f4, getDet f5,
      Nat.add_assoc, max_assoc, max_left_comm, max_comm, Int.cast_zero, PMF.pure_map]

private theorem bufferExit {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s : FieldRAM.State F) (entry dst src draws : ℕ) (copy : Bool)
    (ready : BufferEntry s entry dst src 0)
    (fetch : ∀ i < 6, code[entry+i]? = (bufferCode entry copy)[i]?) :
    advance code 1 (PMF.pure (s,draws)) = PMF.pure ({s with pc:=entry+6},draws) := by
  have f0 : code[entry]? = some (.deterministic (.branchNatEq 69 62 (entry+6) (entry+1))) := by
    simpa [bufferCode] using fetch 0 (by decide)
  have load : code[s.pc]? = some (.deterministic (.branchNatEq 69 62 (entry+6) (entry+1))) :=
    ready.pc ▸ f0
  have run : FieldRAM.step (RandomFieldRAM.deterministicCode code) s = {s with pc:=entry+6} := by
    simp [FieldRAM.step, ready.live, getDet load, ready.left, ready.zero]
  simpa only [Nat.add_zero, advance_zero] using
    advance_literal code s {s with pc:=entry+6} draws 0 ready.live load run

/-- Exact finish conditions for a copy or zeroing pass. The field workspace
is charged for actual source and destination reads, and all other cells survive. -/
structure BufferResult {F : Type*} [Field F] (s z : FieldRAM.State F)
    (entry dst src width : ℕ) (copy : Bool) : Prop where
  pc : z.pc = entry+6
  live : z.status = .running
  charge : z.fieldOps = s.fieldOps
  room : z.fieldSpace ≤ max s.fieldSpace (if copy then max (dst+width) (src+width) else dst+width)
  retainedRoom : s.fieldSpace ≤ z.fieldSpace
  registers : ∀ i, i ≠ 67 → i ≠ 68 → i ≠ 69 → z.naturals i = s.naturals i
  output : ∀ i < width, z.fields (dst+i) = if copy then s.fields (src+i) else 0
  frame : ∀ i, (i < dst ∨ dst+width ≤ i) → z.fields i = s.fields i

/-- Run a real counted program block that copies disjoint banks or clears a
range. This works after any earlier instructions, random draws and trials. -/
theorem bufferCode_correct {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s : FieldRAM.State F) (entry dst src width draws : ℕ)
    (copy : Bool) (ready : BufferEntry s entry dst src width)
    (apart : copy = true → dst+width ≤ src ∨ src+width ≤ dst)
    (fetch : ∀ i < 6, code[entry+i]? = (bufferCode entry copy)[i]?) :
    ∃ z, advance code (6*width+1) (PMF.pure (s,draws)) = PMF.pure (z,draws) ∧
      BufferResult s z entry dst src width copy := by
  induction width generalizing s dst src with
  | zero =>
    let z : FieldRAM.State F := {s with pc:=entry+6}
    exact ⟨z, by simpa only [Nat.mul_zero, Nat.zero_add] using bufferExit code s entry dst src draws copy ready fetch,
      ⟨rfl, ready.live, rfl, le_max_left .., le_rfl, fun _ _ _ _ => rfl,
       fun i hi => (Nat.not_lt_zero i hi).elim, fun _ _ => rfl⟩⟩
  | succ k ih =>
    let y := nextLoop s copy dst src k
    have nxt : BufferEntry y entry (dst+1) (src+1) k := by
      refine ⟨ready.pc,ready.live,?_,?_,?_,?_,?_⟩ <;>
        simp [y, nextLoop, ready.zero, ready.one, Function.update_apply]
    have cut (h : copy = true) : dst+1+k ≤ src+1 ∨ src+1+k ≤ dst+1 := by
      specialize apart h
      omega
    obtain ⟨z, ran, w⟩ := ih y (dst+1) (src+1) nxt cut
    have time : 6*(k+1)+1 = 6+(6*k+1) := by omega
    refine ⟨z, by rw [time, advance_add, bufferOnce code s entry dst src k draws copy ready fetch, ran],
      ⟨w.pc, w.live, w.charge, ?_, (le_max_left ..).trans w.retainedRoom, ?_, ?_, ?_⟩⟩
    · apply w.room.trans
      cases copy <;>
        simp [y, nextLoop, max_le_iff, le_max_left, le_max_right, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;>
        omega
    · intro i a b c
      rw [w.registers i a b c]
      simp [y, nextLoop, Function.update_of_ne a, Function.update_of_ne b, Function.update_of_ne c]
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, w.frame dst (Or.inl (by omega)), Nat.add_zero]
        exact Function.update_self ..
      | succ i =>
        rw [show dst+(i+1)=dst+1+i by omega, w.output i (by omega), show src+(i+1)=src+1+i by omega]
        cases copy with
        | false => rfl
        | true =>
          have ne : src+1+i ≠ dst := by specialize apart rfl; omega
          simp [y, nextLoop, Function.update_of_ne ne]
    · intro i outside
      have ne : i ≠ dst := by omega
      rw [w.frame i (by omega)]
      simp [y, nextLoop, Function.update_of_ne ne]

end ANTLocal.Ch20.Proposal.RIP
end



@[expose] public section
namespace ANTLocal.Ch20.Proposal.RIP

open Polynomial ANTLocal.Computation ANTLocal.Ch19

def saveDegree : List Assignment := [.const 62 0, .add 60 0 62, .add 61 1 62]

def clearSetup : List Assignment :=
  [.const 62 0, .const 65 11, .mul 65 65 60, .const 66 3, .add 65 65 66,
   .add 66 60 63, .add 67 66 62, .const 68 0, .sub 69 65 66]

def saveSetup : List Assignment := [.add 67 65 62, .const 68 0, .add 69 66 62]

def attemptHeaders : List Assignment := [.add 0 61 62, .add 1 66 62]

def loadSetup : List Assignment := [.const 67 0, .add 68 65 62, .add 69 66 62]

def outputHeaders : List Assignment := [.const 0 0, .add 1 66 62]

/-- Place the proposal into the canonical IPT layout, keeping a copy in a
separate field bank so an accepted polynomial can be returned intact. -/
def prepareCode (entry : ℕ) : RandomFieldRAM.Program :=
  controls clearSetup ++ bufferCode (entry+9) false ++ controls saveSetup ++
    bufferCode (entry+18) true ++ controls resetRegs ++ controls attemptHeaders

def workspaceLimit (d : ℕ) : ℕ := 12*d+4

def iptLimit (d : ℕ) : ℕ := 11*d+3

def prepFuel (d : ℕ) : ℕ := 9+(6*(iptLimit d-(d+1))+1)+3+(6*(d+1)+1)+62

theorem get_block (pre part post : RandomFieldRAM.Program) (i : ℕ) (hi : i < part.length) :
    (pre ++ part ++ post)[pre.length+i]? = part[i]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

theorem fetch_block (code pre part post : RandomFieldRAM.Program) (entry : ℕ)
    (fetch : ∀ i < (pre++part++post).length, code[entry+i]? = (pre++part++post)[i]?) :
    ∀ i < part.length, code[entry+pre.length+i]? = part[i]? := by
  intro i hi
  rw [Nat.add_assoc, fetch (pre.length+i) (by simp; omega), get_block _ _ _ _ hi]

/-- The current proposal's registers, dense input and backup after preparation. -/
structure Prepared {F : Type*} [Field F] (s z : FieldRAM.State F) {d : ℕ}
    (q entry : ℕ) (c : Fin d → F) : Prop where
  pc : z.pc = entry+86
  live : z.status = .running
  zero : z.naturals 62 = 0
  one : z.naturals 63 = 1
  degree : z.naturals 60 = d
  card : z.naturals 61 = q
  base : z.naturals 65 = iptLimit d
  width : z.naturals 66 = d+1
  low : ∀ i<60, z.naturals i = if i=0 then q else if i=1 then d+1 else 0
  coefficients : ∀ i < iptLimit d, z.fields i = (monicProposal c).coeff i
  backup : ∀ i ≤ d, z.fields (iptLimit d+i) = (monicProposal c).coeff i
  charge : z.fieldOps = s.fieldOps
  room : z.fieldSpace ≤ workspaceLimit d
  inputRoom : d+1 ≤ z.fieldSpace

-- Compose independently proved control, clearing and copying blocks with their actual offsets.
set_option maxHeartbeats 3000000 in
theorem prepareCode_correct {F : Type*} [Field F] [Fintype F] (code : RandomFieldRAM.Program)
    (s : FieldRAM.State F) (sampleEntry d q draws : ℕ) (c : Fin d → F)
    (live : s.status = .running) (degree : s.naturals 60 = d) (card : s.naturals 61 = q)
    (room : s.fieldSpace ≤ workspaceLimit d)
    (fetch : ∀ i<86, code[sampleEntry+7+i]? = (prepareCode (sampleEntry+7))[i]?) :
    ∃ z, advance code (prepFuel d) (PMF.pure (sampled s sampleEntry c,draws)) = PMF.pure (z,draws) ∧
      Prepared s z q (sampleEntry+7) c := by
  let a := sampled s sampleEntry c
  let p := sampleEntry+7
  have pca : a.pc = p := rfl
  have livea : a.status = .running := live
  have onea : a.naturals 63 = 1 := by simp [a, sampled, atSample]
  have dega : a.naturals 60 = d := by simpa [a, sampled, atSample] using degree
  have qa : a.naturals 61 = q := by simpa [a, sampled, atSample] using card
  let b := afterControls a clearSetup
  obtain ⟨bpc,blive,bfields,bops,bspace⟩ := afterControls_frame a clearSetup
  have b62 : b.naturals 62 = 0 := by simp [b,afterControls,clearSetup,Assignment.apply,FieldRAM.nextNat]
  have b63 : b.naturals 63 = 1 := by simpa [b,afterControls,clearSetup,Assignment.apply,FieldRAM.nextNat] using onea
  have b60 : b.naturals 60 = d := by simpa [b,afterControls,clearSetup,Assignment.apply,FieldRAM.nextNat] using dega
  have b61 : b.naturals 61 = q := by simpa [b,afterControls,clearSetup,Assignment.apply,FieldRAM.nextNat] using qa
  have b65 : b.naturals 65 = iptLimit d := by
    simp [b,afterControls,clearSetup,Assignment.apply,FieldRAM.nextNat, dega, iptLimit, Nat.mul_comm]
  have b66 : b.naturals 66 = d+1 := by
    simp [b,afterControls,clearSetup,Assignment.apply,FieldRAM.nextNat, dega, onea]
  have b67 : b.naturals 67 = d+1 := by
    simp [b,afterControls,clearSetup,Assignment.apply,FieldRAM.nextNat, dega, onea]
  have b68 : b.naturals 68 = 0 := by simp [b,afterControls,clearSetup,Assignment.apply,FieldRAM.nextNat]
  have b69 : b.naturals 69 = iptLimit d-(d+1) := by
    simp [b,afterControls,clearSetup,Assignment.apply,FieldRAM.nextNat, dega, onea, iptLimit, Nat.mul_comm]
  have fs : ∀ i < (prepareCode p).length, code[p+i]?=(prepareCode p)[i]? := by
    intro i h
    exact fetch i (by simpa [prepareCode, controls, clearSetup, bufferCode, saveSetup, resetRegs, attemptHeaders] using h)
  have fs0 : ∀ i<clearSetup.length, code[a.pc+i]?=(controls clearSetup)[i]? := by
    intro i h
    have u := fetch_block code [] (controls clearSetup)
      (bufferCode (p+9) false ++ controls saveSetup ++ bufferCode (p+18) true ++
        controls resetRegs ++ controls attemptHeaders) p (by simpa [prepareCode, List.append_assoc] using fs) i
    simpa [pca, controls] using u (by simpa [controls] using h)
  have run0 : advance code 9 (PMF.pure (a,draws))=PMF.pure (b,draws) :=
    controls_correct code a clearSetup draws livea fs0
  have fs1 : ∀ i<6, code[p+9+i]?=(bufferCode (p+9) false)[i]? := by
    intro i h
    exact fetch_block code (controls clearSetup) (bufferCode (p+9) false)
      (controls saveSetup ++ bufferCode (p+18) true ++ controls resetRegs ++ controls attemptHeaders)
      p (by simpa [prepareCode, List.append_assoc] using fs) i h
  have clearReady : BufferEntry b (p+9) (d+1) 0 (iptLimit d-(d+1)) :=
    ⟨by simpa [b,pca,clearSetup] using bpc, blive.trans livea,b67,b68,b69,b62,b63⟩
  obtain ⟨e, run1, cleared⟩ := bufferCode_correct code b (p+9) (d+1) 0 _ draws false
    clearReady (fun contradiction => Bool.noConfusion contradiction) fs1
  let g := afterControls e saveSetup
  obtain ⟨gpc,glive,gfields,gops,gspace⟩ := afterControls_frame e saveSetup
  have epc : e.pc = p+15 := by simpa [Nat.add_assoc] using cleared.pc
  have elive := cleared.live
  have e62 := (cleared.registers 62 (by decide) (by decide) (by decide)).trans b62
  have e63 := (cleared.registers 63 (by decide) (by decide) (by decide)).trans b63
  have e65 := (cleared.registers 65 (by decide) (by decide) (by decide)).trans b65
  have e66 := (cleared.registers 66 (by decide) (by decide) (by decide)).trans b66
  have fs2 : ∀ i < saveSetup.length, code[e.pc+i]?=(controls saveSetup)[i]? := by
    intro i h
    have u := fetch_block code (controls clearSetup ++ bufferCode (p+9) false) (controls saveSetup)
      (bufferCode (p+18) true ++ controls resetRegs ++ controls attemptHeaders) p
      (by simpa [prepareCode, List.append_assoc] using fs) i (by simpa [controls] using h)
    simpa [epc,controls,clearSetup,bufferCode] using u
  have run2 : advance code 3 (PMF.pure (e,draws))=PMF.pure (g,draws) :=
    controls_correct code e saveSetup draws elive fs2
  have gr : BufferEntry g (p+18) (iptLimit d) 0 (d+1) := by
    refine ⟨by simpa [g,epc,saveSetup,Nat.add_assoc] using gpc, glive.trans elive,?_,?_,?_,?_,?_⟩ <;>
      simp [g,afterControls,saveSetup,Assignment.apply,FieldRAM.nextNat,e62,e63,e65,e66]
  have fs3 : ∀ i < 6, code[p+18+i]?=(bufferCode (p+18) true)[i]? := by
    intro i hi
    exact fetch_block code (controls clearSetup ++ bufferCode (p+9) false ++ controls saveSetup)
      (bufferCode (p+18) true) (controls resetRegs ++ controls attemptHeaders)
      p (by simpa [prepareCode, List.append_assoc] using fs) i hi
  have limit : d+1 ≤ iptLimit d := by unfold iptLimit; omega
  obtain ⟨h, run3, saved⟩ := bufferCode_correct code g (p+18) (iptLimit d) 0 (d+1) draws true
    gr (fun _ => Or.inr (by simpa using limit)) fs3
  let z := afterControls (afterControls h resetRegs) attemptHeaders
  have resetLen : resetRegs.length=60 := by simp [resetRegs]
  have hdrLen : attemptHeaders.length=2 := rfl
  have hp : h.pc=p+24 := by simpa [Nat.add_assoc] using saved.pc
  have fs4 : ∀ i < (resetRegs ++ attemptHeaders).length,
      code[h.pc+i]?=(controls (resetRegs ++ attemptHeaders))[i]? := by
    intro i hi
    have u := fetch_block code
      (controls clearSetup ++ bufferCode (p+9) false ++ controls saveSetup ++ bufferCode (p+18) true)
      (controls (resetRegs++attemptHeaders)) [] p (by simpa [prepareCode, controls, List.append_assoc] using fs)
      i (by simpa [controls] using hi)
    simpa [hp,controls,clearSetup,saveSetup,bufferCode] using u
  have run4 : advance code 62 (PMF.pure (h,draws))=PMF.pure (z,draws) := by
    simpa [z,afterControls,List.foldl_append,resetLen,hdrLen] using
      controls_correct code h (resetRegs++attemptHeaders) draws saved.live fs4
  have resets := afterControls_frame h resetRegs
  have hdr := afterControls_frame (afterControls h resetRegs) attemptHeaders
  have tz : z.fields=h.fields := hdr.2.2.1.trans resets.2.2.1
  have zn (i : ℕ) (h0 : i≠0) (h1 : i≠1) : z.naturals i = (afterControls h resetRegs).naturals i := by
    simp [z,afterControls,attemptHeaders,Assignment.apply,FieldRAM.nextNat,Function.update_of_ne h0,
      Function.update_of_ne h1]
  have hn (i : ℕ) (h67 : i≠67) (h68 : i≠68) (h69 : i≠69) :
      h.naturals i=g.naturals i := saved.registers i h67 h68 h69
  have hn' (i : ℕ) (n67 : i≠67) (n68 : i≠68) (n69 : i≠69) : h.naturals i=b.naturals i := by
    rw [hn i n67 n68 n69]
    simp [g,afterControls,saveSetup,Assignment.apply,FieldRAM.nextNat,
      Function.update_of_ne n67,Function.update_of_ne n68,Function.update_of_ne n69,
      cleared.registers i n67 n68 n69]
  have zn' (i : ℕ) (large : 60 ≤ i) (n67 : i≠67) (n68 : i≠68) (n69 : i≠69) : z.naturals i=b.naturals i := by
    rw [zn i (by omega) (by omega),resetRegs_correct,if_neg (by omega),hn' i n67 n68 n69]
  have zero := (zn' 62 (by decide) (by decide) (by decide) (by decide)).trans b62
  have one := (zn' 63 (by decide) (by decide) (by decide) (by decide)).trans b63
  have dreg := (zn' 60 (by decide) (by decide) (by decide) (by decide)).trans b60
  have qreg := (zn' 61 (by decide) (by decide) (by decide) (by decide)).trans b61
  have basereg := (zn' 65 (by decide) (by decide) (by decide) (by decide)).trans b65
  have wreg := (zn' 66 (by decide) (by decide) (by decide) (by decide)).trans b66
  have a62 : (afterControls h resetRegs).naturals 62=0 := (zn 62 (by decide) (by decide)).symm.trans zero
  have a61 : (afterControls h resetRegs).naturals 61=q := (zn 61 (by decide) (by decide)).symm.trans qreg
  have a66 : (afterControls h resetRegs).naturals 66=d+1 := (zn 66 (by decide) (by decide)).symm.trans wreg
  have roomA : a.fieldSpace≤workspaceLimit d := max_le room (by unfold workspaceLimit;omega)
  have roomE : e.fieldSpace≤workspaceLimit d := by
    have cm := cleared.room
    simp only [Bool.false_eq_true, if_false,bspace] at cm
    apply cm.trans (max_le roomA _)
    unfold workspaceLimit iptLimit
    omega
  have roomH : h.fieldSpace≤workspaceLimit d := by
    apply saved.room.trans
    simp only [if_true,gspace]
    refine max_le roomE (max_le ?_ ?_)
    · unfold workspaceLimit iptLimit; omega
    · unfold workspaceLimit; omega
  refine ⟨z, ?_, ⟨?_, hdr.2.1.trans (resets.2.1.trans saved.live), zero, one,dreg,qreg,basereg,wreg,
    ?_,?_,?_,?_,?_,?_⟩⟩
  · change advance code (prepFuel d) (PMF.pure (a,draws)) = _
    let c1 := 6*(iptLimit d-(d+1))+1
    let c3 := 6*(d+1)+1
    change advance code (9+c1+3+c3+62) (PMF.pure (a,draws)) = _
    rw [advance_add code (9+c1+3+c3) 62, advance_add code (9+c1+3) c3,
      advance_add code (9+c1) 3, advance_add code 9 c1, run0, run1,run2,run3,run4]
  · exact hdr.1.trans (by rw [resets.1,hp,resetLen,hdrLen])
  · intro i hi
    by_cases h0 : i=0
    · subst i; simp [z, afterControls, attemptHeaders, Assignment.apply, FieldRAM.nextNat, a61,a62]
      change (afterControls h resetRegs).naturals 61 + (afterControls h resetRegs).naturals 62 = q
      rw [a61,a62,Nat.add_zero]
    · by_cases h1 : i=1
      · subst i; simp [z, afterControls, attemptHeaders, Assignment.apply, FieldRAM.nextNat, a66,a62]
        change (afterControls h resetRegs).naturals 66 + (afterControls h resetRegs).naturals 62 = d+1
        rw [a66,a62,Nat.add_zero]
      · rw [zn i h0 h1, resetRegs_correct,if_pos hi,if_neg h0,if_neg h1]
  · intro i hi
    rw [tz,saved.frame i (Or.inl hi),gfields]
    by_cases low : i≤d
    · rw [cleared.frame i (Or.inl (by omega)),bfields]
      exact sampled_coeff s sampleEntry c i low
    · have k : i - (d+1) < iptLimit d - (d+1) := by omega
      have z0 := cleared.output (i-(d+1)) k
      rw [show d+1+(i-(d+1))=i by omega] at z0
      simp only [Bool.false_eq_true, if_false] at z0
      rw [z0, coeff_eq_zero_of_natDegree_lt (by rw [monicProposal_natDegree];omega)]
  · intro i hi
    rw [tz, saved.output i (by omega)]
    simp only [if_pos rfl, Nat.zero_add]
    rw [gfields, cleared.frame i (Or.inl (by omega)), bfields]
    exact sampled_coeff s sampleEntry c i hi
  · exact hdr.2.2.2.1.trans (resets.2.2.2.1.trans
      (saved.charge.trans (gops.trans (cleared.charge.trans bops))))
  · rw [hdr.2.2.2.2, resets.2.2.2.2]
    exact roomH
  · rw [hdr.2.2.2.2,resets.2.2.2.2]
    have hb : a.fieldSpace ≤ e.fieldSpace := bspace ▸ cleared.retainedRoom
    have hg : a.fieldSpace ≤ g.fieldSpace := gspace ▸ hb
    exact (le_max_right s.fieldSpace (d+1)).trans (hg.trans saved.retainedRoom)

end ANTLocal.Ch20.Proposal.RIP
end


@[expose] public section
namespace ANTLocal.Ch20.Proposal

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM ANTLocal.Ch19

/-- Concrete standalone IPT instructions shared by the randomized caller. -/
def iptFieldCode : FieldRAM.Program :=
  FrobeniusMachine.OuterEntry.fullCode (FrobeniusMachine.IPTOuter.outerBodyCode 32)

/-- In the caller, the only semantic change to IPT is that its halt returns
to the passed continuation. Field addresses and register numbers stay fixed. -/
def iptAttemptCode (entry resume : ℕ) : FieldRAM.Program :=
  iptFieldCode.map (FrobeniusTestMachine.comparisonRelocate entry resume)

theorem iptAttemptCode_length (entry resume : ℕ) : (iptAttemptCode entry resume).length = 343 := by
  simp [iptAttemptCode,iptFieldCode,FrobeniusMachine.OuterEntry.fullCode,
    FrobeniusMachine.OuterEntry.entryPrefix_length,FrobeniusMachine.IPTOuter.outerBodyCode_length]

private def lowRegs (r : FieldRAM.Instr) : Prop :=
  match r with
  | .natConst a _ | .fieldConst a _ | .branchFieldZero a _ _ => a<60
  | .fieldMove a b | .fieldInv a b | .branchNatEq a b _ _ | .branchNatLt a b _ _ => a<60 ∧ b<60
  | .natAdd a b c | .natSub a b c | .natMul a b c | .natDiv a b c | .natMod a b c
  | .fieldAdd a b c | .fieldSub a b c | .fieldMul a b c => a<60 ∧ b<60 ∧ c<60
  | .natLoad _ _ | .natStore _ _ => False
  | .jump _ | .halt => True

private instance (i : FieldRAM.Instr) : Decidable (lowRegs i) := by
  cases i <;> unfold lowRegs <;> infer_instance

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
-- The check unfolds the 343 fixed instructions and their register operands.
private theorem iptFieldCode_lowRegs : iptFieldCode.all (fun i => decide (lowRegs i)) = true := by decide

/-- Merge the live deterministic core with the caller's untouched high
registers and saved field bank. Past costs and peak space are carried
separately from the canonical trace. -/
def iptOverlay {F : Type*} (ambient : State F) (limit : ℕ) (s : State F) : State F :=
  {s with
    naturals := fun j => if j<60 then s.naturals j else ambient.naturals j
    fields := fun j => if j<limit then s.fields j else ambient.fields j
    fieldOps := s.fieldOps+ambient.fieldOps
    fieldSpace := max s.fieldSpace ambient.fieldSpace}

private theorem updateOverlay {A : Type*} (low high : ℕ → A) (n i : ℕ) (v : A) (hi : i<n) :
    Function.update (fun j => if j<n then low j else high j) i v =
      fun j => if j<n then Function.update low i v j else high j := by
  funext j
  by_cases eq : j=i
  · subst j
    simp [hi]
  · simp only [Function.update_of_ne eq]

private theorem peak_fold (as : List ℕ) (x y : ℕ) :
    as.foldl (fun acc a => max acc (a+1)) (max x y) =
      max (as.foldl (fun acc a => max acc (a+1)) x) y := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons,max_right_comm x y (a+1),ih]

private theorem fold_peak_mem {as : List ℕ} {a : ℕ} (h : a∈as) (x : ℕ) :
    a+1 ≤ as.foldl (fun acc b => max acc (b+1)) x := by
  have mono (xs : List ℕ) (y : ℕ) : y ≤ xs.foldl (fun acc b => max acc (b+1)) y := by
    induction xs generalizing y with
    | nil => exact le_rfl
    | cons b xs ih => exact (le_max_left _ _).trans (ih _)
  induction as generalizing x with
  | nil => contradiction
  | cons b bs ih =>
    simp only [List.mem_cons,List.foldl_cons] at h ⊢
    rcases h with rfl|h
    · exact (le_max_right _ _).trans (mono _ _)
    · exact ih h _

private theorem nextNat_overlay {F : Type*} (ambient s : State F) (limit i v : ℕ) (hi : i<60) :
    nextNat (iptOverlay ambient limit s) i v = iptOverlay ambient limit (nextNat s i v) := by
  simp only [iptOverlay,nextNat,updateOverlay _ _ _ _ _ hi]

private theorem nextField_overlay {F : Type*} (ambient s : State F) (limit i : ℕ) (v : F)
    (as : List ℕ) (cost : ℕ) (hi : i<limit) :
    nextField (iptOverlay ambient limit s) i v as cost =
      iptOverlay ambient limit (nextField s i v as cost) := by
  simp only [nextField,iptOverlay,touch,updateOverlay _ _ _ _ _ hi,peak_fold,List.foldl_cons]
  rw [Nat.add_right_comm s.fieldOps ambient.fieldOps cost,
    max_right_comm _ ambient.fieldSpace (i+1)]

private theorem nextField_inBounds {F : Type*} (s : State F) (i : ℕ) (v : F) (as : List ℕ)
    (cost limit k : ℕ) (h : (nextField s i v as cost).fieldSpace≤limit) (member : k∈i::as) :
    k < limit := by
  have q := (fold_peak_mem member s.fieldSpace).trans h
  omega

set_option maxHeartbeats 900000 in
-- Check the low-state projection for each interpreter opcode.
private theorem step_overlay {F : Type*} [Field F] (code : FieldRAM.Program)
    (ambient s : State F) (limit : ℕ) (i : FieldRAM.Instr)
    (rs : s.status=.running) (fetch : code[s.pc]?=some i)
    (safe : lowRegs i)
    (room : (FieldRAM.step code s).fieldSpace≤limit)
    (good : (FieldRAM.step code s).status≠.fault) :
    FieldRAM.step code (iptOverlay ambient limit s) =
      iptOverlay ambient limit (FieldRAM.step code s) := by
  classical
  have nr (j : ℕ) (h : j<60) : (iptOverlay ambient limit s).naturals j=s.naturals j := by
    simp [iptOverlay,h]
  have fr (j : ℕ) (h : j<limit) : (iptOverlay ambient limit s).fields j=s.fields j := by
    simp [iptOverlay,h]
  have runO : (iptOverlay ambient limit s).status=.running := rs
  have pcO : (iptOverlay ambient limit s).pc=s.pc := rfl
  simp only [FieldRAM.step,rs,runO,pcO,fetch,ne_self_iff_false,if_false] at room good ⊢
  cases i <;> dsimp only at room good ⊢
  case natConst d v => exact nextNat_overlay _ _ _ _ _ safe
  case natAdd dst a b =>
    obtain ⟨d,a',b'⟩ := safe
    simp only [nr _ a',nr _ b',nextNat_overlay _ _ _ _ _ d]
  case natSub dst a b =>
    obtain ⟨d,a',b'⟩ := safe
    simp only [nr _ a',nr _ b',nextNat_overlay _ _ _ _ _ d]
  case natMul dst a b =>
    obtain ⟨d,a',b'⟩ := safe
    simp only [nr _ a',nr _ b',nextNat_overlay _ _ _ _ _ d]
  case natDiv dst a b =>
    obtain ⟨d,a',b'⟩ := safe
    simp only [nr _ a',nr _ b',nextNat_overlay _ _ _ _ _ d]
  case natMod dst a b =>
    obtain ⟨d,a',b'⟩ := safe
    simp only [nr _ a',nr _ b',nextNat_overlay _ _ _ _ _ d]
  case natLoad _ _ => exact False.elim safe
  case natStore _ _ => exact False.elim safe
  case fieldConst dst val =>
    have addr := nextField_inBounds s (s.naturals dst) (val : F) [] 0 limit (s.naturals dst) room (by simp)
    simp only [nr _ safe,nextField_overlay _ _ _ _ _ _ _ addr]
  case fieldMove dst src =>
    obtain ⟨d,sr⟩ := safe
    have dstLoc := nextField_inBounds s (s.naturals dst) (s.fields (s.naturals src))
      [s.naturals src] 0 limit (s.naturals dst) room (by simp)
    have srcLoc := nextField_inBounds s (s.naturals dst) (s.fields (s.naturals src))
      [s.naturals src] 0 limit (s.naturals src) room (by simp)
    simp only [nr _ d,nr _ sr,fr _ srcLoc,nextField_overlay _ _ _ _ _ _ _ dstLoc]
  case fieldAdd dst a b =>
    obtain ⟨d,ar,br⟩ := safe
    let val := s.fields (s.naturals a) + s.fields (s.naturals b)
    have addr (j : ℕ) (h : j∈[s.naturals dst,s.naturals a,s.naturals b]) : j<limit :=
      nextField_inBounds s (s.naturals dst) val [s.naturals a,s.naturals b] 1 limit j room h
    have aLoc := addr (s.naturals a) (by simp)
    have bLoc := addr (s.naturals b) (by simp)
    have dLoc := addr (s.naturals dst) (by simp)
    simp only [nr _ d,nr _ ar,nr _ br,fr _ aLoc,fr _ bLoc,nextField_overlay _ _ _ _ _ _ _ dLoc]
  case fieldSub dst a b =>
    obtain ⟨d,ar,br⟩ := safe
    let val := s.fields (s.naturals a) - s.fields (s.naturals b)
    have addr (j : ℕ) (h : j∈[s.naturals dst,s.naturals a,s.naturals b]) : j<limit :=
      nextField_inBounds s (s.naturals dst) val [s.naturals a,s.naturals b] 1 limit j room h
    have aLoc := addr (s.naturals a) (by simp)
    have bLoc := addr (s.naturals b) (by simp)
    have dLoc := addr (s.naturals dst) (by simp)
    simp only [nr _ d,nr _ ar,nr _ br,fr _ aLoc,fr _ bLoc,nextField_overlay _ _ _ _ _ _ _ dLoc]
  case fieldMul dst a b =>
    obtain ⟨d,ar,br⟩ := safe
    let val := s.fields (s.naturals a) * s.fields (s.naturals b)
    have addr (j : ℕ) (h : j∈[s.naturals dst,s.naturals a,s.naturals b]) : j<limit :=
      nextField_inBounds s (s.naturals dst) val [s.naturals a,s.naturals b] 1 limit j room h
    have aLoc := addr (s.naturals a) (by simp)
    have bLoc := addr (s.naturals b) (by simp)
    have dLoc := addr (s.naturals dst) (by simp)
    simp only [nr _ d,nr _ ar,nr _ br,fr _ aLoc,fr _ bLoc,nextField_overlay _ _ _ _ _ _ _ dLoc]
  case fieldInv dst src =>
    obtain ⟨d,sr⟩ := safe
    by_cases u : IsUnit (s.fields (s.naturals src))
    · simp only [dif_pos u] at room
      let val := ((u.unit⁻¹ : Fˣ) : F)
      have dstLoc := nextField_inBounds s (s.naturals dst) val [s.naturals src] 1 limit
        (s.naturals dst) room (by simp)
      have srcLoc := nextField_inBounds s (s.naturals dst) val [s.naturals src] 1 limit
        (s.naturals src) room (by simp)
      simp only [nr _ d,nr _ sr,fr _ srcLoc,dif_pos u,nextField_overlay _ _ _ _ _ _ _ dstLoc]
    · simp only [dif_neg u] at good
      exact (good rfl).elim
  case branchNatEq a b y n =>
    obtain ⟨ar,br⟩ := safe
    rw [nr _ ar,nr _ br]
    rfl
  case branchNatLt a b y n =>
    obtain ⟨ar,br⟩ := safe
    rw [nr _ ar,nr _ br]
    rfl
  case branchFieldZero a y n =>
    have addr : s.naturals a < limit := by
      have h : s.naturals a+1 ≤ (touch
        {s with pc := if s.fields (s.naturals a)=0 then y else n, fieldOps := s.fieldOps+1}
        [s.naturals a]).fieldSpace := by
        simpa only [touch] using fold_peak_mem (by simp : s.naturals a ∈ [s.naturals a]) s.fieldSpace
      exact Nat.lt_of_succ_le (h.trans room)
    have ha : a<60 := safe
    simp only [iptOverlay,touch,peak_fold,rs,if_pos ha,if_pos addr,
      Nat.add_right_comm s.fieldOps ambient.fieldOps 1]
  case jump n => rfl
  case halt =>
    rw [nr 1 (by decide)]
    simp only [iptOverlay,max_right_comm s.fieldSpace ambient.fieldSpace (s.naturals 1)]

private theorem step_room {F : Type*} [Field F] (code : FieldRAM.Program) (s : State F) :
    s.fieldSpace ≤ (FieldRAM.step code s).fieldSpace := by
  by_cases r : s.status=.running
  · cases fetch : code[s.pc]? with
    | none => simpa [FieldRAM.step,r,fetch] using (le_refl s.fieldSpace)
    | some i =>
      cases i <;> simp [FieldRAM.step,r,fetch,nextNat,nextField,touch]
      split <;> simp
  · simp [FieldRAM.step,r]

private theorem run_room {F : Type*} [Field F] (code : FieldRAM.Program) (input : FieldRAM.Input F)
    (m n : ℕ) (hm : m≤n) : (run code input m).fieldSpace≤(run code input n).fieldSpace := by
  obtain ⟨k,rfl⟩ : ∃ k, n=m+k := ⟨n-m,(Nat.add_sub_of_le hm).symm⟩
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,FieldRAM.run]
    exact ih.trans (step_room _ _)

section CanonicalWitness
open FrobeniusMachine.IPTInput FrobeniusMachine.IPTOuter FrobeniusMachine.OuterEntry

set_option maxHeartbeats 2600000 in
-- Compose the exact startup and comparison witnesses before abstracting their fuel.
private theorem canonicalIpt_tight {F : Type*} [Field F] [Fintype F] (f : F[X])
    (hf : f.Monic) (hd : 0<f.natDegree) :
    ∃ (fuel : ℕ) (b : Bool),
      let s := run iptFieldCode (polynomialInput [Fintype.card F] [f]) fuel
      s.status=.done ∧ readOutput s=⟨[b.toNat],[]⟩ ∧ (b=true ↔ Irreducible f) ∧
      s.fieldOps≤25*f.natDegree^3*Nat.size (Fintype.card F) ∧ s.fieldSpace≤11*f.natDegree+3 := by
  let body := outerBodyCode 32
  let code := fullCode body
  have placed : ∀ j < 311, code[32+j]? = (outerBodyCode 32)[j]? := by
    intro j _
    change (entryPrefix ++ body)[32+j]? = body[j]?
    have room : entryPrefix.length ≤ 32 + j := by rw [entryPrefix_length]; omega
    rw [List.getElem?_append_right room,entryPrefix_length,Nat.add_sub_cancel_left]
  have finishGet : ∀ j < 4, code[339+j]? = finishCode[j]? := by
    intro j hj
    have slot : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases slot with rfl|rfl|rfl|rfl <;> rfl
  classical
  let d := f.natDegree
  let q := Fintype.card F
  let input := polynomialInput [q] [f]
  have hq : 0 < q := Fintype.card_pos
  by_cases linear : f.natDegree = 1
  · obtain ⟨prime,ticks,ops,space,exec,charge,cap⟩ := startupLinear f q body hf linear hq finishGet
    obtain ⟨done,op,e1,e2⟩ := exec
    have hsize : input.fields.length = 2 := by
      change (FieldRAM.initial input).fieldSpace=2
      exact (setup_input_headers q f).2.2.1.trans (by omega)
    have cap' : space ≤ 11*f.natDegree+3 := by
      change space ≤ input.fields.length + 5 at cap
      omega
    have ops0 : (run iptFieldCode input ticks).fieldOps=ops := e1
    have space0 : (run iptFieldCode input ticks).fieldSpace=space := e2
    refine ⟨ticks,true,done,op,by simp [prime],?_,space0.le.trans cap'⟩
    change (run iptFieldCode input ticks).fieldOps≤_
    rw [ops0]
    omega
  · have large : 2 ≤ d := by dsimp [d]; omega
    obtain ⟨t, ht⟩ : ∃ t, startupFuel q = t := ⟨_, rfl⟩
    let u := iptFrobeniusResidue q f 0
    have entered := startupPower f q body hf large hq
    rw [ht] at entered
    obtain ⟨pc,live,regs,banks,remaining,saved,small,free,cap⟩ := entered
    have ready : OuterReady (run code input t) 32 d q (d/2) f u :=
      ⟨pc,live,regs,banks,remaining,saved,small⟩
    have count : 0<d/2 := by omega
    obtain ⟨fuel,done,out,ops,space⟩ :=
      outerBody_correct code input t 32 d q (d/2) f u large rfl hf hq count le_rfl placed ready
    have correct : IPTAssembly.earlyLoop q f (d/2) u = true ↔ Irreducible f :=
      IPTAssembly.earlyVerdict_eq_true_iff hf hd
    have charged : (run code input (t+fuel)).fieldOps ≤ (d/2)*IPTCost.testBudget d q := by
      have eq : (run code input t).fieldOps=0 := free
      simpa only [eq,Nat.zero_add] using ops
    have total : (d/2)*IPTCost.testBudget d q ≤ 25*d^3*Nat.size q := by
      simpa using IPTCost.concrete_loop_budget d q hd (Nat.size_pos.mpr hq)
    exact ⟨t+fuel,_,done,out,correct,charged.trans total,
      space.trans (max_le (cap.trans (by omega)) le_rfl)⟩

end CanonicalWitness

private theorem run_frozen {F : Type*} [Field F] (code : FieldRAM.Program) (input : Input F)
    (time extra : ℕ) (hs : (run code input time).status≠.running) :
    run code input (time+extra) = run code input time := by
  induction extra with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,FieldRAM.run,ih]
    simp [FieldRAM.step,hs]

private theorem fault_before_done_absurd {F : Type*} [Field F] (code : FieldRAM.Program)
    (input : Input F) (a endTime : ℕ) (le : a≤endTime)
    (fault : (run code input a).status=.fault) (done : (run code input endTime).status=.done) :
    False := by
  have froz := run_frozen code input a (endTime-a) (by rw [fault]; decide)
  rw [Nat.add_sub_of_le le] at froz
  rw [froz,fault] at done
  cases done

private theorem firstIptHalt {F : Type*} [Field F] (input : Input F)
    (endTime : ℕ) (done : (run iptFieldCode input endTime).status=.done) :
    ∃ fuel, 0<fuel ∧ run iptFieldCode input fuel=run iptFieldCode input endTime ∧
      (∀ k<fuel, (run iptFieldCode input k).status=.running ∧
        ∃ i, iptFieldCode[(run iptFieldCode input k).pc]?=some i) := by
  classical
  have existsDone : ∃ n : ℕ, (run iptFieldCode input n).status=.done := ⟨endTime,done⟩
  let fuel := Nat.find existsDone
  have term : (run iptFieldCode input fuel).status=.done := Nat.find_spec existsDone
  have bounded : fuel≤endTime := Nat.find_min' _ done
  have nz : 0<fuel := by
    by_contra! h
    have e : fuel=0 := by omega
    rw [e] at term
    simp [run,initial] at term
  have eqDone := run_frozen iptFieldCode input fuel (endTime-fuel) (by rw [term]; decide)
  rw [Nat.add_sub_of_le bounded] at eqDone
  refine ⟨fuel,nz,eqDone.symm,?_⟩
  intro k hk
  let s := run iptFieldCode input k
  have active : s.status=.running := by
    cases h : s.status with
    | running => rfl
    | done => exact (Nat.find_min existsDone hk h).elim
    | fault => exact (fault_before_done_absurd iptFieldCode input k fuel (by omega) h term).elim
  refine ⟨active,?_⟩
  cases fetch : iptFieldCode[s.pc]? with
  | some i => exact ⟨i,rfl⟩
  | none =>
    have fault : (run iptFieldCode input (k+1)).status=.fault := by
      rw [FieldRAM.run]
      change (FieldRAM.step iptFieldCode s).status=.fault
      simp [FieldRAM.step,active,fetch]
    exact (fault_before_done_absurd iptFieldCode input (k+1) fuel (by omega) fault term).elim

open FrobeniusTestMachine

private theorem linked_running {F : Type*} (entry resume : ℕ) (s : State F)
    (hs : s.status=.running) :
    comparisonLinkedState entry resume s = {s with pc:=entry+s.pc} := by
  simp [comparisonLinkedState,hs]

private theorem linked_step_running {F : Type*} [Field F]
    (code : FieldRAM.Program) (entry resume limit : ℕ) (ambient s : State F) (i : Instr)
    (active : s.status=.running) (get : iptFieldCode[s.pc]?=some i)
    (placed : code[entry+s.pc]?=some (comparisonRelocate entry resume i))
    (room : (FieldRAM.step iptFieldCode s).fieldSpace≤limit)
    (next : (FieldRAM.step iptFieldCode s).status=.running) :
    FieldRAM.step code (comparisonLinkedState entry resume (iptOverlay ambient limit s)) =
      comparisonLinkedState entry resume (iptOverlay ambient limit (FieldRAM.step iptFieldCode s)) := by
  have low := List.all_eq_true.mp iptFieldCode_lowRegs _ (List.mem_of_getElem? get)
  have framed := step_overlay iptFieldCode ambient s limit i active get
    (of_decide_eq_true low) room (by rw [next]; decide)
  set t := iptOverlay ambient limit s with tEq
  have onset : t.status=.running := active
  have tg : iptFieldCode[t.pc]?=some i := get
  have pl : code[entry+t.pc]?=some (comparisonRelocate entry resume i) := placed
  have next' : (FieldRAM.step iptFieldCode t).status=.running := by rw [framed]; exact next
  have shifted := comparisonRelocate_step code iptFieldCode entry resume t i onset tg pl next'
  rw [framed] at shifted
  rw [linked_running entry resume t onset,
    linked_running entry resume _ (show (iptOverlay ambient limit (FieldRAM.step iptFieldCode s)).status=.running from next)]
  exact shifted

private theorem halt_of_nextDone {F : Type*} [Field F]
    (s : State F) (i : Instr) (rs : s.status=.running) (get : iptFieldCode[s.pc]?=some i)
    (done : (FieldRAM.step iptFieldCode s).status=.done) : i=.halt := by
  classical
  cases i <;> simp [FieldRAM.step,rs,get,nextNat,nextField,touch] at done ⊢
  split at done <;> simp_all

private theorem linked_step_done {F : Type*} [Field F]
    (code : FieldRAM.Program) (entry resume limit : ℕ) (ambient s : State F) (i : Instr)
    (active : s.status=.running) (get : iptFieldCode[s.pc]?=some i)
    (placed : code[entry+s.pc]?=some (comparisonRelocate entry resume i))
    (done : (FieldRAM.step iptFieldCode s).status=.done)
    (empty : (FieldRAM.readOutput (FieldRAM.step iptFieldCode s)).fields=[]) :
    FieldRAM.step code (comparisonLinkedState entry resume (iptOverlay ambient limit s)) =
      comparisonLinkedState entry resume (iptOverlay ambient limit (FieldRAM.step iptFieldCode s)) := by
  obtain rfl : i=.halt := halt_of_nextDone s i active get done
  have width : (FieldRAM.step iptFieldCode s).naturals 1=0 := by
    have h := congrArg List.length empty
    simpa [FieldRAM.readOutput] using h
  have w0 : s.naturals 1=0 := by simpa [FieldRAM.step,active,get] using width
  have place : code[entry+s.pc]?=some (.jump resume) := placed
  rw [linked_running entry resume _ (show (iptOverlay ambient limit s).status=.running from active)]
  simp only [FieldRAM.step,iptOverlay,active,get,place,ne_self_iff_false,if_false,
    comparisonLinkedState,if_true,w0,max_zero]

/-- Exact handoff for the common test. Only the low 60 natural registers
and field cells below the actual IPT workspace need the canonical values. -/
structure IptAttemptReady {F : Type*} [Field F] [Fintype F]
    (s : State F) (entry : ℕ) (f : F[X]) : Prop where
  pc : s.pc=entry
  running : s.status=.running
  registers : ∀ i<60,
    s.naturals i=(initial (polynomialInput [Fintype.card F] [f])).naturals i
  coefficients : ∀ i<11*f.natDegree+3,
    s.fields i=(initial (polynomialInput [Fintype.card F] [f])).fields i
  space : (polynomialInput [Fintype.card F] [f]).fields.length≤s.fieldSpace

private theorem ready_link {F : Type*} [Field F] [Fintype F]
    (s : State F) (entry resume : ℕ) (f : F[X]) (ready : IptAttemptReady s entry f) :
    s = comparisonLinkedState entry resume
      (iptOverlay s (11*f.natDegree+3) (initial (polynomialInput [Fintype.card F] [f]))) := by
  let base := initial (polynomialInput [Fintype.card F] [f])
  let limit := 11*f.natDegree+3
  have nat : (fun j => if j<60 then base.naturals j else s.naturals j)=s.naturals := by
    funext j
    by_cases h : j<60
    · exact (if_pos h).trans (ready.registers j h).symm
    · exact if_neg h
  have fld : (fun j => if j<limit then base.fields j else s.fields j)=s.fields := by
    funext j
    by_cases h : j<limit
    · exact (if_pos h).trans (ready.coefficients j h).symm
    · exact if_neg h
  rw [linked_running entry resume _ (show (iptOverlay s limit base).status=.running from rfl)]
  change s = {
    pc := entry + 0,
    naturals := fun j => if j<60 then base.naturals j else s.naturals j,
    fields := fun j => if j<limit then base.fields j else s.fields j,
    status := .running, fieldOps := 0+s.fieldOps,
    fieldSpace := max base.fieldSpace s.fieldSpace}
  have room : base.fieldSpace≤s.fieldSpace := ready.space
  rw [Nat.add_zero,Nat.zero_add,nat,fld,max_eq_right room,← ready.pc,← ready.running]

private theorem initialReadout {F : Type*} [Field F] (s : State F) (b : Bool)
    (out : FieldRAM.readOutput s = ⟨[b.toNat],[]⟩) :
    s.naturals 0=1 ∧ s.naturals 1=0 ∧ s.naturals 2=b.toNat := by
  have lenN : s.naturals 0 = 1 := by
    have h := congrArg (fun (o : FieldRAM.Output F) => o.naturals.length) out
    simpa [FieldRAM.readOutput] using h
  have lenF : s.naturals 1 = 0 := by
    have h := congrArg (fun (o : FieldRAM.Output F) => o.fields.length) out
    simpa [FieldRAM.readOutput] using h
  have reg : s.naturals 2=b.toNat := by
    have h := congrArg (fun (o : FieldRAM.Output F) => o.naturals) out
    simpa [FieldRAM.readOutput,lenN,List.ofFn_succ] using h
  exact ⟨lenN,lenF,reg⟩

set_option maxHeartbeats 2000000 in
-- Keep the canonical steps symbolic while transporting all run prefixes.
private theorem attempt_prefixes {F : Type*} [Field F] [Fintype F]
    (code : FieldRAM.Program) (start : State F) (entry resume : ℕ) (f : F[X]) (fuel : ℕ)
    (fetch : ∀ k<343, code[entry+k]?=(iptAttemptCode entry resume)[k]?)
    (ready : IptAttemptReady start entry f)
    (active : ∀ k<fuel, let s := run iptFieldCode (polynomialInput [Fintype.card F] [f]) k
      s.status=.running ∧ ∃ i, iptFieldCode[s.pc]?=some i)
    (done : (run iptFieldCode (polynomialInput [Fintype.card F] [f]) fuel).status=.done)
    (empty : (readOutput (run iptFieldCode (polynomialInput [Fintype.card F] [f]) fuel)).fields=[])
    (room : (run iptFieldCode (polynomialInput [Fintype.card F] [f]) fuel).fieldSpace≤11*f.natDegree+3)
    (k : ℕ) (hk : k≤fuel) :
    (FieldRAM.step code)^[k] start =
      comparisonLinkedState entry resume
        (iptOverlay start (11*f.natDegree+3) (run iptFieldCode (polynomialInput [Fintype.card F] [f]) k)) := by
  induction k with
  | zero => exact ready_link start entry resume f ready
  | succ k ih =>
    let input := polynomialInput [Fintype.card F] [f]
    let s := run iptFieldCode input k
    obtain ⟨rs,i,get⟩ := active k (by omega)
    have l : iptFieldCode.length = 343 := by simpa only [iptAttemptCode,List.length_map] using iptAttemptCode_length entry resume
    have bnd : s.pc < 343 := by
      by_contra! h
      rw [List.getElem?_eq_none (by rw [l]; exact h)] at get
      cases get
    have pl : code[entry+s.pc]?=some (comparisonRelocate entry resume i) := by
      rw [fetch _ bnd,iptAttemptCode,List.getElem?_map,get]
      rfl
    have nextSpace : (FieldRAM.step iptFieldCode s).fieldSpace≤11*f.natDegree+3 :=
      (run_room iptFieldCode input (k+1) fuel hk).trans room
    rw [Function.iterate_succ_apply', ih (by omega),FieldRAM.run]
    by_cases last : k+1=fuel
    · have endState : FieldRAM.step iptFieldCode s=run iptFieldCode input fuel := by rw [←last,FieldRAM.run]
      exact linked_step_done code entry resume _ start s _ rs get pl
        (endState.symm ▸ done) (endState.symm ▸ empty)
    · have progress := (active (k+1) (by omega)).1
      exact linked_step_running code entry resume _ start s _ rs get pl nextSpace progress

/-- One actual linked IPT test preserves the caller's saved coefficients
and high registers. Upon returning to the continuation it emits the same
coprimality verdict as standalone IPT and keeps all earlier charges. -/
structure IptAttemptResult {F : Type*} [Field F] [Fintype F]
    (start z : State F) (resume : ℕ) (f : F[X]) (b : Bool) : Prop where
  pc : z.pc=resume
  running : z.status=.running
  flag : z.naturals 2=b.toNat
  output : readOutput z=⟨[b.toNat],[]⟩
  correct : b=true ↔ Irreducible f
  charge : z.fieldOps≤start.fieldOps+25*f.natDegree^3*Nat.size (Fintype.card F)
  space : z.fieldSpace≤max start.fieldSpace (11*f.natDegree+3)
  registers : ∀ j, 60≤j → z.naturals j=start.naturals j
  coefficients : ∀ j, 11*f.natDegree+3≤j → z.fields j=start.fields j

set_option maxHeartbeats 2000000 in
-- Rewrite only the proved linked endpoint, retaining arbitrary caller state.
theorem iptAttempt_executes {F : Type*} [Field F] [Fintype F]
    (code : FieldRAM.Program) (start : State F) (entry resume : ℕ) (f : F[X])
    (mf : f.Monic) (hd : 0<f.natDegree)
    (fetch : ∀ k<343, code[entry+k]?=(iptAttemptCode entry resume)[k]?)
    (ready : IptAttemptReady start entry f) :
    ∃ (fuel : ℕ) (b : Bool), 0<fuel ∧
      IptAttemptResult start ((FieldRAM.step code)^[fuel] start) resume f b ∧
      ∀ k<fuel, let s := (FieldRAM.step code)^[k] start
        s.status=.running ∧ ∃ i<343, s.pc=entry+i := by
  let input := polynomialInput [Fintype.card F] [f]
  let limit := 11*f.natDegree+3
  obtain ⟨endTime,b,done,out,verdict,ops,space⟩ := canonicalIpt_tight f mf hd
  obtain ⟨fuel,pos,endEq,active⟩ := firstIptHalt input endTime done
  have done' : (run iptFieldCode input fuel).status=.done := by rw [endEq]; exact done
  have out' : readOutput (run iptFieldCode input fuel)=⟨[b.toNat],[]⟩ := by rw [endEq]; exact out
  have empty : (readOutput (run iptFieldCode input fuel)).fields=[] :=
    congrArg FieldRAM.Output.fields out'
  have space' : (run iptFieldCode input fuel).fieldSpace≤limit := by rw [endEq]; exact space
  have advance := attempt_prefixes code start entry resume f fuel fetch ready active done' empty space'
  let before := run iptFieldCode input fuel
  obtain ⟨h0,h1,h2⟩ := initialReadout before b out'
  have reached : (FieldRAM.step code)^[fuel] start =
      {iptOverlay start limit before with pc:=resume,status:=.running} := by
    rw [advance fuel le_rfl, comparisonLinkedState]
    exact if_pos done'
  have bounds : before.fieldOps≤25*f.natDegree^3*Nat.size (Fintype.card F) := by
    change (run iptFieldCode input fuel).fieldOps≤_
    rw [endEq]
    exact ops
  refine ⟨fuel,b,pos,?_,?_⟩
  · rw [reached]
    constructor
    · rfl
    · rfl
    · exact h2
    · have r0 : (iptOverlay start limit before).naturals 0=1 := h0
      have r1 : (iptOverlay start limit before).naturals 1=0 := h1
      have r2 : (iptOverlay start limit before).naturals 2=b.toNat := h2
      change readOutput (iptOverlay start limit before)=_
      simp [readOutput,r0,r1,List.ofFn_succ,r2]
    · exact verdict
    · change before.fieldOps+start.fieldOps≤_
      omega
    · exact max_le (space'.trans (le_max_right _ _)) (le_max_left _ _)
    · intro j hj
      exact if_neg (not_lt_of_ge hj)
    · intro j hj
      exact if_neg (not_lt_of_ge hj)
  · intro k hk
    have eq := advance k hk.le
    rw [eq]
    obtain ⟨runK,i,get⟩ := active k hk
    rw [linked_running entry resume _ (show (iptOverlay start limit (run iptFieldCode input k)).status=.running from runK)]
    refine ⟨runK,(run iptFieldCode input k).pc,?_,rfl⟩
    have l : iptFieldCode.length=343 := by simpa only [iptAttemptCode,List.length_map] using iptAttemptCode_length entry resume
    by_contra! h
    rw [List.getElem?_eq_none (by rw [l]; exact h)] at get
    cases get

/-- Inject the relocated test into the random interpreter as deterministic
instructions. The uniform instruction is left to the calling sampler. -/
def countedIptAttemptCode (entry resume : ℕ) : RandomFieldRAM.Program :=
  liftFieldProgram (iptAttemptCode entry resume)

theorem countedIptAttemptCode_length (entry resume : ℕ) :
    (countedIptAttemptCode entry resume).length=343 := by
  simp [countedIptAttemptCode,liftFieldProgram,iptAttemptCode_length]

private theorem countedStep_at_deterministic {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s : State F) (draws : ℕ) (op : FieldRAM.Instr)
    (running : s.status=.running) (fetch : code[s.pc]?=some (.deterministic op)) :
    countedRandomStep code (s,draws) =
      PMF.pure (FieldRAM.step (RandomFieldRAM.deterministicCode code) s,draws) := by
  simp [countedRandomStep,RandomFieldRAM.step,running,fetch,PMF.pure_map]

/-- Run the linked test directly in a random machine without resampling,
resetting accumulated costs, or overwriting the protected coefficient bank.
At the continuation, register 2 is the verified predicate on the proposal. -/
theorem countedLinkedIpt_correct {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (start : State F) (entry resume draws : ℕ) (f : F[X])
    (mf : f.Monic) (hd : 0<f.natDegree)
    (fetch : ∀ k<343, code[entry+k]?=(countedIptAttemptCode entry resume)[k]?)
    (ready : IptAttemptReady start entry f) :
    ∃ (fuel : ℕ) (b : Bool), 0<fuel ∧
      let z := (FieldRAM.step (RandomFieldRAM.deterministicCode code))^[fuel] start
      continueCountedKernel code fuel (start,draws)=PMF.pure (z,draws) ∧
        IptAttemptResult start z resume f b := by
  let raw := RandomFieldRAM.deterministicCode code
  have localCode (j : ℕ) (hj : j<343) : raw[entry+j]?=(iptAttemptCode entry resume)[j]? := by
    simp only [raw,RandomFieldRAM.deterministicCode,List.getElem?_map,fetch j hj,
      countedIptAttemptCode,liftFieldProgram]
    cases (iptAttemptCode entry resume)[j]? <;> rfl
  obtain ⟨fuel,b,pos,result,active⟩ :=
    iptAttempt_executes raw start entry resume f mf hd localCode ready
  have replay (k : ℕ) (hk : k≤fuel) :
      continueCountedKernel code k (start,draws) = PMF.pure ((FieldRAM.step raw)^[k] start,draws) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have lt : k<fuel := by omega
      obtain ⟨rs,j,jb,pc⟩ := active k lt
      let s := (FieldRAM.step raw)^[k] start
      have j' : j<(iptAttemptCode entry resume).length := by rw [iptAttemptCode_length]; exact jb
      have e : code[s.pc]?=some (.deterministic ((iptAttemptCode entry resume)[j]'j')) := by
        rw [pc,fetch j jb,countedIptAttemptCode,liftFieldProgram,List.getElem?_map,
          List.getElem?_eq_getElem j']
        rfl
      unfold continueCountedKernel at ih ⊢
      rw [Function.iterate_succ_apply',ih lt.le,PMF.pure_bind,Function.iterate_succ_apply']
      exact countedStep_at_deterministic code s draws _ rs e
  exact ⟨fuel,b,pos,replay fuel le_rfl,result⟩
end ANTLocal.Ch20.Proposal
end


@[expose] public section
namespace ANTLocal.Ch20.Proposal.RIP

open Polynomial ANTLocal.Computation

/-- The states constructed by the random sampler's clearing and saving blocks
are legal literal inputs to the linked deterministic test. -/
theorem Prepared.toReady {F : Type*} [Field F] [Fintype F]
    {s z : FieldRAM.State F} {d prepEntry : ℕ} {c : Fin d → F}
    (ready : Prepared s z (Fintype.card F) prepEntry c) :
    IptAttemptReady z (prepEntry+86) (monicProposal c) := by
  let f := monicProposal c
  let q := Fintype.card F
  have hdr := FrobeniusMachine.IPTInput.setup_input_headers q f
  have deg : f.natDegree=d := monicProposal_natDegree c
  refine ⟨ready.pc,ready.live,?_,?_,?_⟩
  · intro i hi
    rw [ready.low i hi]
    rcases i with _ | _ | i
    · exact hdr.1.symm
    · simpa [deg] using hdr.2.1.symm
    · change 0 = (FieldRAM.initial (polynomialInput [q] [f])).naturals (i+2)
      simp [FieldRAM.initial, polynomialInput]
  · intro i hi
    rw [hdr.2.2.2]
    exact ready.coefficients i (by simpa [monicProposal_natDegree,iptLimit] using hi)
  · have width := hdr.2.2.1
    change (polynomialInput [q] [f]).fields.length=f.natDegree+1 at width
    rw [width,deg]
    exact ready.inputRoom

end ANTLocal.Ch20.Proposal.RIP
end


@[expose] public section
namespace ANTLocal.Ch20.Proposal.RIP

open Polynomial ANTLocal.Computation ANTLocal.Ch19

/-- Resume at the saved coefficient bank on success or sample another
polynomial on failure. The copy is free in the field-arithmetic cost model. -/
def finishAttemptFuel (d : ℕ) (accepted : Bool) : ℕ :=
  if accepted then 1 + (3 + ((6*(d+1)+1) + (2+1))) else 1

private theorem moveToVerdictBranch {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (z : FieldRAM.State F) (draws : ℕ) (b : Bool)
    (pc : z.pc = 439) (live : z.status = .running)
    (flag : z.naturals 2 = b.toNat) (one : z.naturals 63 = 1)
    (fetch : code[439]? = some (.deterministic (.branchNatEq 2 63 440 3))) :
    advance code 1 (PMF.pure (z,draws)) =
      PMF.pure ({z with pc := if b then 440 else 3},draws) := by
  have curr : code[z.pc]? = some (.deterministic (.branchNatEq 2 63 440 3)) := pc ▸ fetch
  have step : FieldRAM.step (RandomFieldRAM.deterministicCode code) z =
      {z with pc := if b then 440 else 3} := by
    cases b <;> simp [FieldRAM.step, RandomFieldRAM.deterministicCode, List.getElem?_map,
      curr, live, flag, one]
  simpa only [Nat.add_zero, advance_zero] using
    advance_literal code z _ draws 0 live curr step

set_option maxHeartbeats 2000000 in
-- Keep each verified subroutine abstract while proving the suffix frames.
/-- An actual linked test rejoins the sampler on rejection. On acceptance
the physical instructions restore the saved proposal and halt with its
coefficient list as output. Both paths preserve the draw and field-operation
counts already earned by the test. -/
theorem finishAttempt_correct {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s attempt z : FieldRAM.State F)
    {d : ℕ} (q prepEntry draws : ℕ) (c : Fin d → F) (b : Bool)
    (prepared : Prepared s attempt q prepEntry c)
    (result : IptAttemptResult attempt z 439 (monicProposal c) b)
    (branch : code[439]? = some (.deterministic (.branchNatEq 2 63 440 3)))
    (load : ∀ i < loadSetup.length, code[440+i]? = (controls loadSetup)[i]?)
    (copy : ∀ i < 6, code[443+i]? = (bufferCode 443 true)[i]?)
    (headers : ∀ i < outputHeaders.length, code[449+i]? = (controls outputHeaders)[i]?)
    (halt : code[451]? = some (.deterministic .halt)) :
    ∃ t, advance code (finishAttemptFuel d b) (PMF.pure (z,draws)) = PMF.pure (t,draws) ∧
      t.naturals 60=d ∧ t.naturals 61=q ∧ t.fieldOps=z.fieldOps ∧
      t.fieldSpace≤workspaceLimit d ∧
      (if b then t.status=.done ∧
        FieldRAM.readOutput t=⟨[],polynomialCoefficients (monicProposal c)⟩
       else t.pc=3 ∧ t.status=.running) := by
  have z60 := (result.registers 60 (by decide)).trans prepared.degree
  have z61 := (result.registers 61 (by decide)).trans prepared.card
  have z62 := (result.registers 62 (by decide)).trans prepared.zero
  have z63 := (result.registers 63 (by decide)).trans prepared.one
  have z65 := (result.registers 65 (by decide)).trans prepared.base
  have z66 := (result.registers 66 (by decide)).trans prepared.width
  have room : z.fieldSpace≤workspaceLimit d := by
    apply result.space.trans
    rw [monicProposal_natDegree]
    exact max_le prepared.room (by unfold workspaceLimit; omega)
  have observe := moveToVerdictBranch code z draws b result.pc result.running result.flag z63 branch
  cases b
  · refine ⟨{z with pc:=3}, ?_, z60,z61,rfl,room,rfl,result.running⟩
    exact observe
  · let a := {z with pc := 440}
    have apc : a.pc=440 := rfl
    have alive : a.status=.running := result.running
    let e := afterControls a loadSetup
    obtain ⟨epc,elive,efields,eops,espace⟩ := afterControls_frame a loadSetup
    have first : advance code 3 (PMF.pure (a,draws))=PMF.pure (e,draws) :=
      controls_correct code a loadSetup draws alive load
    have setup : BufferEntry e 443 0 (iptLimit d) (d+1) := by
      refine ⟨by rw [epc,apc]; rfl, elive.trans alive, ?_,?_,?_,?_,?_⟩ <;>
        simp [e,a,afterControls,loadSetup,Assignment.apply,FieldRAM.nextNat,z62,z63,z65,z66]
    have apart : 0+(d+1) ≤ iptLimit d := by unfold iptLimit; omega
    obtain ⟨g, second, copied⟩ := bufferCode_correct code e 443 0 (iptLimit d) (d+1)
      draws true setup (fun _ => Or.inl apart) copy
    let h := afterControls g outputHeaders
    have hg : g.pc=449 := copied.pc
    have next : advance code 2 (PMF.pure (g,draws))=PMF.pure (h,draws) :=
      controls_correct code g outputHeaders draws copied.live (by simpa [hg] using headers)
    obtain ⟨hpc,hlive,hfields,hops,hspace⟩ := afterControls_frame g outputHeaders
    have hp : h.pc=451 := by rw [hpc,hg]; rfl
    have hn (i : ℕ) (h67 : i≠67) (h68 : i≠68) (h69 : i≠69) :
        g.naturals i = z.naturals i := by
      rw [copied.registers i h67 h68 h69]
      simp [e,a,afterControls,loadSetup,Assignment.apply,FieldRAM.nextNat,
        Function.update_of_ne h67,Function.update_of_ne h68, Function.update_of_ne h69]
    have n62 := (hn 62 (by decide) (by decide) (by decide)).trans z62
    have n66 := (hn 66 (by decide) (by decide) (by decide)).trans z66
    have h0 : h.naturals 0=0 := by
      simp [h,afterControls,outputHeaders,Assignment.apply,FieldRAM.nextNat]
    have h1 : h.naturals 1=d+1 := by
      simp [h,afterControls,outputHeaders,Assignment.apply,FieldRAM.nextNat,n62,n66]
    have nout (i : ℕ) (i0 : i≠0) (i1 : i≠1) : h.naturals i=g.naturals i := by
      simp [h,afterControls,outputHeaders,Assignment.apply,FieldRAM.nextNat,
        Function.update_of_ne i0,Function.update_of_ne i1]
    let t : FieldRAM.State F := {h with status:=.done,fieldSpace:=max h.fieldSpace (d+1)}
    have fetchH : code[h.pc]?=some (.deterministic .halt) := hp ▸ halt
    have hl : h.status = .running := hlive.trans copied.live
    have haltStep : FieldRAM.step (RandomFieldRAM.deterministicCode code) h=t := by
      simp [FieldRAM.step,RandomFieldRAM.deterministicCode,List.getElem?_map,fetchH,
        hl,h1,t]
    have last : advance code 1 (PMF.pure (h,draws))=PMF.pure (t,draws) := by
      simpa only [Nat.add_zero, advance_zero] using
        advance_literal code h t draws 0 hl fetchH haltStep
    refine ⟨t, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · rw [finishAttemptFuel,if_pos rfl,advance_add,
        show advance code 1 (PMF.pure (z,draws))=PMF.pure (a,draws) from observe,
        advance_add,first,advance_add,second,advance_add,next,last]
    · exact (nout 60 (by decide) (by decide)).trans
        ((hn 60 (by decide) (by decide) (by decide)).trans z60)
    · exact (nout 61 (by decide) (by decide)).trans
        ((hn 61 (by decide) (by decide) (by decide)).trans z61)
    · exact hops.trans (copied.charge.trans eops)
    · change max h.fieldSpace (d+1)≤workspaceLimit d
      refine max_le ?_ (by unfold workspaceLimit; omega)
      rw [hspace]
      apply copied.room.trans
      simp only [if_true, Nat.zero_add]
      rw [show e.fieldSpace = z.fieldSpace from espace]
      refine max_le room (max_le (by unfold workspaceLimit; omega) ?_)
      unfold workspaceLimit iptLimit
      omega
    · have restored (i : ℕ) (hi : i<d+1) : h.fields i=(monicProposal c).coeff i := by
        rw [hfields]
        have transferred := copied.output i hi
        simp only [Nat.zero_add, if_true] at transferred
        rw [show e.fields = z.fields from efields] at transferred
        apply transferred.trans
        change z.fields (iptLimit d+i) = _
        have saved := result.coefficients (iptLimit d+i) (by
          rw [monicProposal_natDegree]
          unfold iptLimit
          omega)
        exact saved.trans (prepared.backup i (by omega))
      have fieldOutput : (FieldRAM.readOutput t).fields = polynomialCoefficients (monicProposal c) := by
        unfold FieldRAM.readOutput
        change List.ofFn (fun i : Fin (h.naturals 1) => h.fields i.val) = _
        simp only [h1,polynomialCoefficients,monicProposal_natDegree]
        congr 1
        funext i
        exact restored _ i.isLt
      have naturalOutput : (FieldRAM.readOutput t).naturals = [] := by
        simp [FieldRAM.readOutput,t,h0]
      change FieldRAM.Output.mk (FieldRAM.readOutput t).naturals (FieldRAM.readOutput t).fields = _
      rw [naturalOutput,fieldOutput]

end ANTLocal.Ch20.Proposal.RIP
end


@[expose] public section
namespace ANTLocal.Ch20.Proposal.RIP

open Polynomial ANTLocal.Computation ANTLocal.Ch19

/-- The executable random irreducible-polynomial generator. The same program
runs over every finite field and uses no external oracle for the trial. -/
def ripProgram : RandomFieldRAM.Program :=
  controls saveDegree ++ sampleCode 3 ++ prepareCode 10 ++
    countedIptAttemptCode 96 439 ++ [.deterministic (.branchNatEq 2 63 440 3)] ++
    controls loadSetup ++ bufferCode 443 true ++ controls outputHeaders ++ [.deterministic .halt]

private theorem saveLength : (controls saveDegree).length = 3 := by decide

private theorem sampleLength : (sampleCode 3).length = 7 := by decide

private theorem prepareLength : (prepareCode 10).length = 86 := by decide

private theorem iptLength : (countedIptAttemptCode 96 439).length = 343 := countedIptAttemptCode_length 96 439

private theorem loadLength : (controls loadSetup).length = 3 := by decide

private theorem copyLength : (bufferCode 443 true).length = 6 := by decide

private theorem headersLength : (controls outputHeaders).length = 2 := by decide

theorem ripProgram_length : ripProgram.length = 452 := by
  simp only [ripProgram, List.length_append, saveLength, sampleLength, prepareLength, iptLength, loadLength, copyLength, headersLength,
    List.length_cons, List.length_nil, Nat.reduceAdd]

private theorem rip_save (i : ℕ) (hi : i < saveDegree.length) :
    ripProgram[0 + i]? = (controls saveDegree)[i]? := by
  let pre : RandomFieldRAM.Program :=
    []
  let post : RandomFieldRAM.Program :=
    (sampleCode 3) ++ (prepareCode 10) ++ (countedIptAttemptCode 96 439) ++ [.deterministic (.branchNatEq 2 63 440 3)] ++ (controls loadSetup) ++ (bufferCode 443 true) ++ (controls outputHeaders) ++ [.deterministic .halt]
  have split : ripProgram = pre ++ (controls saveDegree) ++ post := by
    simp only [ripProgram, pre, post, List.nil_append, List.append_nil, List.append_assoc]
  have index : pre.length = 0 := by
    simp only [pre, List.length_append, saveLength, sampleLength, prepareLength, iptLength, loadLength, copyLength, headersLength,
      List.length_cons, List.length_nil, Nat.reduceAdd]
  rw [split]
  have h := get_block pre (controls saveDegree) post i (by simpa only [controls, List.length_map] using hi)
  rw [index] at h
  exact h

theorem rip_sample (i : ℕ) (hi : i < 7) :
    ripProgram[3 + i]? = (sampleCode 3)[i]? := by
  let pre : RandomFieldRAM.Program :=
    (controls saveDegree)
  let post : RandomFieldRAM.Program :=
    (prepareCode 10) ++ (countedIptAttemptCode 96 439) ++ [.deterministic (.branchNatEq 2 63 440 3)] ++ (controls loadSetup) ++ (bufferCode 443 true) ++ (controls outputHeaders) ++ [.deterministic .halt]
  have split : ripProgram = pre ++ (sampleCode 3) ++ post := by
    simp only [ripProgram, pre, post, List.nil_append, List.append_nil, List.append_assoc]
  have index : pre.length = 3 := by
    simp only [pre, List.length_append, saveLength, sampleLength, prepareLength, iptLength, loadLength, copyLength, headersLength,
      List.length_cons, List.length_nil, Nat.reduceAdd]
  rw [split]
  have h := get_block pre (sampleCode 3) post i (by rw [sampleLength]; exact hi)
  rw [index] at h
  exact h

theorem rip_prepare (i : ℕ) (hi : i < 86) :
    ripProgram[10 + i]? = (prepareCode 10)[i]? := by
  let pre : RandomFieldRAM.Program :=
    (controls saveDegree) ++ (sampleCode 3)
  let post : RandomFieldRAM.Program :=
    (countedIptAttemptCode 96 439) ++ [.deterministic (.branchNatEq 2 63 440 3)] ++ (controls loadSetup) ++ (bufferCode 443 true) ++ (controls outputHeaders) ++ [.deterministic .halt]
  have split : ripProgram = pre ++ (prepareCode 10) ++ post := by
    simp only [ripProgram, pre, post, List.nil_append, List.append_nil, List.append_assoc]
  have index : pre.length = 10 := by
    simp only [pre, List.length_append, saveLength, sampleLength, prepareLength, iptLength, loadLength, copyLength, headersLength,
      List.length_cons, List.length_nil, Nat.reduceAdd]
  rw [split]
  have h := get_block pre (prepareCode 10) post i (by rw [prepareLength]; exact hi)
  rw [index] at h
  exact h

theorem rip_ipt (i : ℕ) (hi : i < 343) :
    ripProgram[96 + i]? = (countedIptAttemptCode 96 439)[i]? := by
  let pre : RandomFieldRAM.Program :=
    (controls saveDegree) ++ (sampleCode 3) ++ (prepareCode 10)
  let post : RandomFieldRAM.Program :=
    [.deterministic (.branchNatEq 2 63 440 3)] ++ (controls loadSetup) ++ (bufferCode 443 true) ++ (controls outputHeaders) ++ [.deterministic .halt]
  have split : ripProgram = pre ++ (countedIptAttemptCode 96 439) ++ post := by
    simp only [ripProgram, pre, post, List.nil_append, List.append_nil, List.append_assoc]
  have index : pre.length = 96 := by
    simp only [pre, List.length_append, saveLength, sampleLength, prepareLength, iptLength, loadLength, copyLength, headersLength,
      List.length_cons, List.length_nil, Nat.reduceAdd]
  rw [split]
  have h := get_block pre (countedIptAttemptCode 96 439) post i (by rw [iptLength]; exact hi)
  rw [index] at h
  exact h

theorem rip_branch : ripProgram[439]? = some (.deterministic (.branchNatEq 2 63 440 3)) := by
  let pre : RandomFieldRAM.Program :=
    (controls saveDegree) ++ (sampleCode 3) ++ (prepareCode 10) ++ (countedIptAttemptCode 96 439)
  let post : RandomFieldRAM.Program :=
    (controls loadSetup) ++ (bufferCode 443 true) ++ (controls outputHeaders) ++ [.deterministic .halt]
  have split : ripProgram = pre ++ [.deterministic (.branchNatEq 2 63 440 3)] ++ post := by
    simp only [ripProgram, pre, post, List.nil_append, List.append_nil, List.append_assoc]
  have index : pre.length = 439 := by
    simp only [pre, List.length_append, saveLength, sampleLength, prepareLength, iptLength, loadLength, copyLength, headersLength,
      List.length_cons, List.length_nil, Nat.reduceAdd]
  rw [split]
  have h := get_block pre [.deterministic (.branchNatEq 2 63 440 3)] post 0 (by decide)
  rw [index] at h
  exact h

theorem rip_load (i : ℕ) (hi : i < loadSetup.length) :
    ripProgram[440 + i]? = (controls loadSetup)[i]? := by
  let pre : RandomFieldRAM.Program :=
    (controls saveDegree) ++ (sampleCode 3) ++ (prepareCode 10) ++ (countedIptAttemptCode 96 439) ++ [.deterministic (.branchNatEq 2 63 440 3)]
  let post : RandomFieldRAM.Program :=
    (bufferCode 443 true) ++ (controls outputHeaders) ++ [.deterministic .halt]
  have split : ripProgram = pre ++ (controls loadSetup) ++ post := by
    simp only [ripProgram, pre, post, List.nil_append, List.append_nil, List.append_assoc]
  have index : pre.length = 440 := by
    simp only [pre, List.length_append, saveLength, sampleLength, prepareLength, iptLength, loadLength, copyLength, headersLength,
      List.length_cons, List.length_nil, Nat.reduceAdd]
  rw [split]
  have h := get_block pre (controls loadSetup) post i (by simpa only [controls, List.length_map] using hi)
  rw [index] at h
  exact h

theorem rip_copy (i : ℕ) (hi : i < 6) :
    ripProgram[443 + i]? = (bufferCode 443 true)[i]? := by
  let pre : RandomFieldRAM.Program :=
    (controls saveDegree) ++ (sampleCode 3) ++ (prepareCode 10) ++ (countedIptAttemptCode 96 439) ++ [.deterministic (.branchNatEq 2 63 440 3)] ++ (controls loadSetup)
  let post : RandomFieldRAM.Program :=
    (controls outputHeaders) ++ [.deterministic .halt]
  have split : ripProgram = pre ++ (bufferCode 443 true) ++ post := by
    simp only [ripProgram, pre, post, List.nil_append, List.append_nil, List.append_assoc]
  have index : pre.length = 443 := by
    simp only [pre, List.length_append, saveLength, sampleLength, prepareLength, iptLength, loadLength, copyLength, headersLength,
      List.length_cons, List.length_nil, Nat.reduceAdd]
  rw [split]
  have h := get_block pre (bufferCode 443 true) post i (by rw [copyLength]; exact hi)
  rw [index] at h
  exact h

theorem rip_headers (i : ℕ) (hi : i < outputHeaders.length) :
    ripProgram[449 + i]? = (controls outputHeaders)[i]? := by
  let pre : RandomFieldRAM.Program :=
    (controls saveDegree) ++ (sampleCode 3) ++ (prepareCode 10) ++ (countedIptAttemptCode 96 439) ++ [.deterministic (.branchNatEq 2 63 440 3)] ++ (controls loadSetup) ++ (bufferCode 443 true)
  let post : RandomFieldRAM.Program :=
    [.deterministic .halt]
  have split : ripProgram = pre ++ (controls outputHeaders) ++ post := by
    simp only [ripProgram, pre, post, List.nil_append, List.append_nil, List.append_assoc]
  have index : pre.length = 449 := by
    simp only [pre, List.length_append, saveLength, sampleLength, prepareLength, iptLength, loadLength, copyLength, headersLength,
      List.length_cons, List.length_nil, Nat.reduceAdd]
  rw [split]
  have h := get_block pre (controls outputHeaders) post i (by simpa only [controls, List.length_map] using hi)
  rw [index] at h
  exact h

theorem rip_halt : ripProgram[451]? = some (.deterministic .halt) := by
  let pre : RandomFieldRAM.Program :=
    (controls saveDegree) ++ (sampleCode 3) ++ (prepareCode 10) ++ (countedIptAttemptCode 96 439) ++ [.deterministic (.branchNatEq 2 63 440 3)] ++ (controls loadSetup) ++ (bufferCode 443 true) ++ (controls outputHeaders)
  let post : RandomFieldRAM.Program :=
    []
  have split : ripProgram = pre ++ [.deterministic .halt] ++ post := by
    simp only [ripProgram, pre, post, List.nil_append, List.append_nil, List.append_assoc]
  have index : pre.length = 451 := by
    simp only [pre, List.length_append, saveLength, sampleLength, prepareLength, iptLength, loadLength, copyLength, headersLength,
      List.length_cons, List.length_nil, Nat.reduceAdd]
  rw [split]
  have h := get_block pre [.deterministic .halt] post 0 (by decide)
  rw [index] at h
  exact h

/-- The first three instructions retain the requested degree and field size
while preserving the zero operation and draw counts. -/
theorem rip_start {F : Type*} [Field F] [Fintype F] (d : ℕ) :
    ∃ s, countedRandomRun ripProgram (⟨[d,Fintype.card F],[]⟩ : FieldRAM.Input F) 3 =
      PMF.pure (s,0) ∧ s.pc = 3 ∧ s.status = .running ∧
      s.naturals 60 = d ∧ s.naturals 61 = Fintype.card F ∧
      s.fieldOps = 0 ∧ s.fieldSpace ≤ workspaceLimit d := by
  let input : FieldRAM.Input F := ⟨[d,Fintype.card F],[]⟩
  let initial := FieldRAM.initial input
  have pc : initial.pc = 0 := rfl
  have live : initial.status = .running := rfl
  let s := afterControls initial saveDegree
  have same : ∀ i < saveDegree.length, ripProgram[initial.pc + i]? = (controls saveDegree)[i]? := by
    intro i hi
    exact rip_save i hi
  have stepped : advance ripProgram 3 (PMF.pure (initial,0)) = PMF.pure (s,0) :=
    controls_correct ripProgram initial saveDegree 0 live same
  have run : countedRandomRun ripProgram input 3 = PMF.pure (s,0) := by
    rw [RejectionLoop.countedRun_eq_runPrefix]
    exact stepped
  refine ⟨s,run,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [s,afterControls,saveDegree,Assignment.apply,FieldRAM.nextNat,initial,FieldRAM.initial,input]

end ANTLocal.Ch20.Proposal.RIP
end


@[expose] public section
namespace ANTLocal.Ch20.Proposal.RIP

open Polynomial ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.Proposal.RejectionLoop ANTLocal.Ch20.Proposal.TrialAccounting
open scoped ENNReal

/-- The actual restart location with its preserved input and bounded workspace. -/
structure Ready {F : Type*} [Fintype F] (d : ℕ) (s : FieldRAM.State F × ℕ) : Prop where
  pc : s.1.pc = 3
  live : s.1.status = .running
  degree : s.1.naturals 60 = d
  size : s.1.naturals 61 = Fintype.card F
  room : s.1.fieldSpace ≤ workspaceLimit d

/-- This predicate models the already verified computed result of IPT. -/
noncomputable def accepts {F : Type*} [Field F] {d : ℕ} (c : Fin d → F) : Bool := by
  classical
  exact decide (Irreducible (monicProposal c))

theorem accepts_correct {F : Type*} [Field F] {d : ℕ} (c : Fin d → F) :
    accepts c = true ↔ Irreducible (monicProposal c) := by
  classical
  simp [accepts]

def sampledTrial {F : Type*} [Field F] {d : ℕ} (s : FieldRAM.State F × ℕ)
    (c : Fin d → F) : FieldRAM.State F × ℕ := (sampled s.1 3 c, s.2+d)

-- Keep each physical execution time separate when composing the deterministic tail.
set_option maxHeartbeats 2500000 in
theorem rip_trial {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 0 < d)
    (s : FieldRAM.State F × ℕ) (ready : Ready d s) (c : Fin d → F) :
    ∃ k t, TrialCompletion (code := ripProgram) (accept := accepts) (Ready d) sampledTrial
      (wordOutput d) (d+25*d^3*Nat.size (Fintype.card F)) (workspaceLimit d) s c k t := by
  let q := Fintype.card F
  let n := s.2+d
  obtain ⟨a, ha, prepared⟩ := prepareCode_correct ripProgram s.1 3 d q n c
    ready.live ready.degree ready.size ready.room rip_prepare
  have positive : 0 < (monicProposal c).natDegree := by rwa [monicProposal_natDegree]
  obtain ⟨k, b, _, compared, result⟩ := countedLinkedIpt_correct ripProgram a 96 439 n
    (monicProposal c) (monicProposal_monic c) positive rip_ipt prepared.toReady
  let z := (FieldRAM.step (RandomFieldRAM.deterministicCode ripProgram))^[k] a
  have comp : advance ripProgram k (PMF.pure (a,n)) = PMF.pure (z,n) := compared
  obtain ⟨t, ht, degree, card, charge, room, outcome⟩ := finishAttempt_correct ripProgram s.1 a z
    q 10 n c b prepared result rip_branch rip_load rip_copy rip_headers rip_halt
  have verdict : b = accepts c := by
    cases b with
    | false =>
      cases h : accepts c
      · rfl
      · have h' := result.correct.mpr ((accepts_correct c).mp h)
        contradiction
    | true => exact ((accepts_correct c).mpr (result.correct.mp rfl)).symm
  refine ⟨prepFuel d+k+finishAttemptFuel d b, (t,n), ⟨?_,?_,room,?_,?_⟩⟩
  · change advance ripProgram _ (PMF.pure (sampled s.1 3 c,n)) = PMF.pure (t,n)
    rw [advance_add ripProgram (prepFuel d+k) (finishAttemptFuel d b),
      advance_add ripProgram (prepFuel d) k, ha, comp, ht]
  · change t.fieldOps+(s.2+d) ≤ s.1.fieldOps+s.2+(d+25*d^3*Nat.size q)
    rw [charge]
    have h : z.fieldOps ≤ a.fieldOps + 25*(monicProposal c).natDegree^3*Nat.size q := result.charge
    rw [prepared.charge,monicProposal_natDegree] at h
    omega
  · intro h
    have done : b = true := verdict.trans h
    simpa only [if_pos done, wordOutput] using outcome
  · intro h
    have reject : b = false := verdict.trans h
    obtain ⟨pc, live⟩ := (show t.pc = 3 ∧ t.status = .running from by
      simpa [reject] using outcome)
    exact ⟨pc, live, degree, card, room⟩

/-- A single fixed tape samples, issues IPT, then either writes the sampled
polynomial or starts the next independent trial. Its probability and resource
claims concern the actual counted machine started from the book input. -/
theorem rip_at_degree {F : Type*} [Field F] [Fintype F] (d : ℕ) (hd : 0 < d) :
    let I : FieldRAM.Input F := ⟨[d,Fintype.card F],[]⟩
    let bound : ℕ := 52*d^4*Nat.size (Fintype.card F)
    (RandomFieldRAM.LasVegasWithin ripProgram I
      (fun out ↦ ∃ f : F[X], f.Monic ∧ Irreducible f ∧ f.natDegree=d ∧ canonicalPolynomialOutput out f)
      bound bound ∧
      ∀ f : F[X], f.Monic → Irreducible f → f.natDegree=d →
        RandomFieldRAM.outputProbability ripProgram I ⟨[],polynomialCoefficients f⟩ =
          1/(Nat.card {g : F[X] // g.Monic ∧ Irreducible g ∧ g.natDegree=d} : ℝ≥0∞)) ∧
      CountedRandomFieldRAM.expectedOperations ripProgram I ≤ bound := by
  have sampleLaw (s : FieldRAM.State F × ℕ) (ready : Ready d s) :
      runPrefix (countedRandomStep ripProgram) (4*d+4) s =
        (drawCoefficients F d).map (sampledTrial s) := by
    rcases s with ⟨base,draws⟩
    exact sampleCode_law ripProgram base 3 d draws ready.pc ready.live ready.degree rip_sample
  obtain ⟨T, hReady, events, resources⟩ := trace_of_physical_trial (code := ripProgram)
    (draw := drawCoefficients F d) (accept := accepts) (Ready d) (4*d+4)
    (by omega) sampledTrial (wordOutput d) (d+25*d^3*Nat.size (Fintype.card F))
    (workspaceLimit d) sampleLaw (fun _ h => h.live)
    (fun _ h _ => h.live) (rip_trial hd)
  obtain ⟨s, enter, pc, live, degree, card, free, space⟩ := rip_start (F := F) d
  have ready : T.Ready (s,0) := by rw [hReady]; exact ⟨pc, live, degree, card, space⟩
  have noCharge : totalFieldOperations (s,0) = 0 := by simpa [totalFieldOperations] using free
  exact generator_at_degree events resources hd accepts_correct 3 (s,0) ready enter noCharge

end ANTLocal.Ch20.Proposal.RIP
end

@[expose] public section
namespace ANTLocal.Ch20.Theorem_20_1_2

open ANTLocal.Computation

/-- Source RIP with expected operations charging both field arithmetic and
independent uniform coefficient draws. -/
theorem random_irreducible_generation_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F],
        ANTLocal.Ch20.countedUniformIrreducibleGenerator (F := F) code
          (fun l ↦ C*l^4*Nat.size (Fintype.card F)) := by
  refine ⟨Proposal.RIP.ripProgram,52,by decide,?_⟩
  intro F _ _
  exact ⟨fun d hd => (Proposal.RIP.rip_at_degree (F := F) d hd).1,
    fun d hd => (Proposal.RIP.rip_at_degree (F := F) d hd).2⟩

/-- Source RIP with the arithmetic-only projection of the cost counter. -/
theorem random_irreducible_generation :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F],
      ANTLocal.Ch20.uniformIrreducibleGenerator (F := F) code
        (fun l ↦ C*l^4*Nat.size (Fintype.card F)) := by
  obtain ⟨code,C,pos,verified⟩ := random_irreducible_generation_counted
  exact ⟨code,C,pos,fun F _ _ => (verified F).1⟩

end ANTLocal.Ch20.Theorem_20_1_2
end
