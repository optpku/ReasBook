/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Coordinates
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2RefinedSupport
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Assemble
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.SplitDrift
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.ENNReal.Inv

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial UniqueFactorizationMonoid
open ANTLocal.Ch20.Proposal.TrialAccounting
open ANTLocal.Ch20.Berlekamp.Probability
open scoped BigOperators ENNReal Classical

variable {F : Type*} [Field F] [Fintype F]

/-- Pull out two specific coordinates of a basis sample, retaining all
other coordinates as independent unused randomness. -/
private noncomputable def splitPair {ι : Type*} (i j : ι) (ne : i≠j) :
    (ι → F) ≃ (F×F)×({t : {x : ι // x≠i} // t≠⟨j,ne.symm⟩} → F) := by
  classical
  exact (Equiv.funSplitAt i F).trans
    ((Equiv.prodCongr (Equiv.refl F) (Equiv.funSplitAt ⟨j,ne.symm⟩ F)).trans
      (Equiv.prodAssoc F F _).symm)

private theorem splitPair_apply {ι : Type*} (i j : ι) (ne : i≠j) (z : ι→F) :
    (splitPair i j ne z).1 = (z i,z j) := rfl

private theorem uniform_indicator {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop)
    [DecidablePred P] :
    mean (PMF.uniformOfFintype α) (fun a => if P a then 1 else 0) =
      ENNReal.ofReal (uniformProbability α P) := by
  have pos : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [uniformProbability,ENNReal.ofReal_div_of_pos pos]
  simp only [ENNReal.ofReal_natCast]
  unfold mean
  simp only [tsum_fintype,PMF.uniformOfFintype_apply,mul_ite,mul_one,mul_zero]
  rw [← Finset.sum_filter,Finset.sum_const,Fintype.card_subtype]
  rw [nsmul_eq_mul,div_eq_mul_inv]

/-- The exact finite sampling law bounds the probability that the two chosen
prime components receive the same split decision. -/
theorem pair_agreement_mean {ι : Type*} [Fintype ι] {r : ℕ}
    (e : (Fin r→F) ≃ (ι→F)) (i j : ι) (ne : i≠j) :
    mean (PMF.uniformOfFintype (Fin r→F))
      (fun a => if Agree (splitterZero F) (e a i) (e a j) then 1 else 0) ≤ (5 / 9 : ℝ≥0∞) := by
  classical
  let split := splitPair (F:=F) i j ne
  let E := e.trans (split.trans
    (Equiv.prodCongr (Equiv.funUnique (Fin 1) (F×F)).symm (Equiv.refl _)))
  have val (a : Fin r→F) :
      Survives (splitterZero F) (E a).1 ↔ Agree (splitterZero F) (e a i) (e a j) := by
    change (∀ t : Fin 1, Agree (splitterZero F) (split (e a)).1.1 (split (e a)).1.2) ↔ _
    rw [splitPair_apply]
    exact ⟨fun h => h 0, fun h _ => h⟩
  rw [uniform_indicator]
  have eq :
      uniformProbability (Fin r→F) (fun a => Agree (splitterZero F) (e a i) (e a j)) =
        uniformProbability (Fin r→F) (fun a => Survives (splitterZero F) (E a).1) := by
    congr 1
    funext a
    exact propext (val a).symm
  rw [eq,show (5/9 : ℝ≥0∞) = ENNReal.ofReal (5/9 : ℝ) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<9)]
    norm_num]
  apply ENNReal.ofReal_le_ofReal
  by_cases hF : ringChar F=2
  · rw [even_splitter_history_failure hF 1 E,pow_one]
    norm_num
  · simpa using odd_splitter_history_failure_le hF 1 E

variable [DecidableEq F]

/-- The exact scalar test classifies an irreducible factor by its CRT
coordinate, also when the machine evaluates a congruent reduced test. -/
theorem divisor_of_splitter_iff {p b a v : F[X]} (c : F) (hp : Irreducible p)
    (dp : p∣b) (coord : AdjoinRoot.mk p a=algebraMap F (AdjoinRoot p) c)
    (reduced : b∣(splitter F).comp a-v) :
    p∣v ↔ c∈splitterZero F := by
  letI : Fact (Irreducible p) := ⟨hp⟩
  have same : AdjoinRoot.mk p ((splitter F).comp a)=AdjoinRoot.mk p v :=
    AdjoinRoot.mk_eq_mk.mpr (dp.trans reduced)
  have value : AdjoinRoot.mk p ((splitter F).comp a) =
      algebraMap F (AdjoinRoot p) ((splitter F).eval c) := by
    have xa : a.eval₂ (algebraMap F (AdjoinRoot p)) (AdjoinRoot.root p) =
        algebraMap F (AdjoinRoot p) c := by
      rw [←Polynomial.aeval_def,AdjoinRoot.aeval_eq,coord]
    rw [←AdjoinRoot.aeval_eq,Polynomial.aeval_def,Polynomial.eval₂_comp,xa,Polynomial.eval₂_hom]
  rw [←AdjoinRoot.mk_eq_zero,←same,value,mem_splitterZero,map_eq_zero_iff _ (algebraMap F (AdjoinRoot p)).injective]

/-- Different scalar decisions force a divide into two positive-degree parts. -/
theorem proper_split_of_disagreement {p q b a v : F[X]} {x y : F}
    (bm : b.Monic) (hp : Irreducible p) (hq : Irreducible q)
    (dp : p∣b) (dq : q∣b) (rx : AdjoinRoot.mk p a=algebraMap F (AdjoinRoot p) x)
    (ry : AdjoinRoot.mk q a=algebraMap F (AdjoinRoot q) y)
    (reduced : b∣(splitter F).comp a-v) (diff : ¬Agree (splitterZero F) x y) :
    0<(monicGCD v b).natDegree ∧ 0<(b/monicGCD v b).natDegree := by
  obtain ⟨ma,mb,prod,_⟩ := EDFMachine.split_outputs bm v
  obtain ⟨_,spec⟩ := EqualDegreeOutput.monicGCD_spec v b bm
  let d := monicGCD v b
  have ap : p∣d ↔ x∈splitterZero F :=
    (spec p).trans ((and_iff_left dp).trans (divisor_of_splitter_iff x hp dp rx reduced))
  have aq : q∣d ↔ y∈splitterZero F :=
    (spec q).trans ((and_iff_left dq).trans (divisor_of_splitter_iff y hq dq ry reduced))
  constructor
  · apply ma.natDegree_pos.mpr
    intro h
    have h' : d=1 := h
    apply diff
    have p0 : ¬ p ∣ d := fun hdiv => hp.not_isUnit (isUnit_of_dvd_one (h' ▸ hdiv))
    have q0 : ¬ q ∣ d := fun hdiv => hq.not_isUnit (isUnit_of_dvd_one (h' ▸ hdiv))
    exact iff_of_false (fun h => p0 (ap.mpr h)) (fun h => q0 (aq.mpr h))
  · apply mb.natDegree_pos.mpr
    intro eq
    have same : d=b := by
      change d*(b/d)=b at prod
      have right : b/d=1 := eq
      rw [right,mul_one] at prod
      exact prod
    exact diff (iff_of_true (ap.mp (by rwa [same])) (aq.mp (by rwa [same])))

end ANTLocal.Ch20.Berlekamp.B2Machine
end

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial UniqueFactorizationMonoid
open ANTLocal.Ch20.Proposal.TrialAccounting
open ANTLocal.Ch20.Berlekamp.Probability
open scoped BigOperators ENNReal Classical

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- When the active factor count is short of the basis dimension, there is a
reducible block among the old slots of the pass. -/
theorem BlockAgenda.reducible_slot {r : ℕ} {f : F[X]} {g : Fin r→F[X]} {ps : List F[X]}
    (h : BlockAgenda f ps) (fm : f.Monic) (sf : Squarefree f)
    (basis : ValidBasis f g) (small : ps.length < r) :
    ∃ b ∈ ps, ¬ Irreducible b := by
  by_contra! all
  have aux (xs : List F[X]) (good : ∀ p∈xs, p.Monic ∧ Irreducible p) :
      (normalizedFactors xs.prod).card=xs.length := by
    induction xs with
    | nil => simp
    | cons p rest ih =>
      have pm := good p (by simp)
      have restGood : ∀ q∈rest, q.Monic ∧ Irreducible q := fun q hq => good q (by simp [hq])
      have mr := (EDFMachine.degree_of_agenda (fun q hq => (restGood q hq).1)).1
      rw [List.prod_cons,normalizedFactors_mul pm.1.ne_zero mr.ne_zero,
        normalizedFactors_irreducible pm.2,pm.1.normalize_eq_self,Multiset.card_add,ih restGood]
      simp [Nat.add_comm]
  have c := aux ps (fun p hp => ⟨(h.positive p hp).1,all p hp⟩)
  rw [h.product,←basis_factor_count fm sf basis] at c
  omega

/-- A single exact Berlekamp basis sample splits a specified reducible
block with probability at least `4/9`. In the probability proof we pick
two irreducibles algebraically; the program chooses neither of them. -/
theorem reducible_failure_mean {r : ℕ} {f b : F[X]} {g : Fin r→F[X]}
    (fm : f.Monic) (sf : Squarefree f) (basis : ValidBasis f g)
    (bm : b.Monic) (bp : 0 < b.natDegree) (bd : b∣f) (nonirred : ¬Irreducible b)
    (v : (Fin r→F) → F[X])
    (reduced : ∀ a, b∣(splitter F).comp (samplePolynomial g a)-v a) :
    mean (PMF.uniformOfFintype (Fin r→F))
      (fun a => if 0 < (monicGCD (v a) b).natDegree ∧
        0 < (b/monicGCD (v a) b).natDegree then 0 else 1) ≤ (5/9:ℝ≥0∞) := by
  let bs := BlockAgenda.initial bm bp
  have two : 2 ≤ (normalizedFactors b).card := by
    by_contra! tooSmall
    have atLeast := bs.slotCount_normalized
    have exactOne : [b].length = (normalizedFactors b).card := by
      simp only [List.length_cons,List.length_nil] at atLeast ⊢
      omega
    exact nonirred (bs.irreducible_of_length exactOne b (by simp))
  obtain ⟨pb,bprod,bgood,binj,_,_⟩ := normalized_family b bm (sf.squarefree_of_dvd bd)
  let u : Fin (normalizedFactors b).card := ⟨0,by omega⟩
  let w : Fin (normalizedFactors b).card := ⟨1,by omega⟩
  have ne : u≠w := fun h => by
    have := congrArg Fin.val h
    contradiction
  have divides (u' : Fin (normalizedFactors b).card) : pb u' ∣ b :=
    bprod ▸ Finset.dvd_prod_of_mem pb (Finset.mem_univ u')
  obtain ⟨p,prod,good,_,cop,each⟩ := normalized_family f fm sf
  obtain ⟨i,hi⟩ := each (pb u) (bgood u).1 (bgood u).2 ((divides u).trans bd)
  obtain ⟨j,hj⟩ := each (pb w) (bgood w).1 (bgood w).2 ((divides w).trans bd)
  have ij : i≠j := by
    intro e
    subst j
    exact ne (binj (hi.symm.trans hj))
  obtain ⟨e,coords⟩ := basis_coordinates p prod (fun k => (good k).2) cop basis
  refine (mean_mono_support _ (g:=fun a => if Agree (splitterZero F) (e a i) (e a j) then 1 else 0)
    (fun a _ => ?_)).trans (pair_agreement_mean e i j ij)
  by_cases agreement : Agree (splitterZero F) (e a i) (e a j)
  · simp only [if_pos agreement]
    split <;> simp
  · have spl := proper_split_of_disagreement bm (good i).2 (good j).2
      (hi.symm ▸ divides u) (hj.symm ▸ divides w) (coords a i) (coords a j) (reduced a) agreement
    simp only [if_neg agreement,if_pos spl,le_refl]

end ANTLocal.Ch20.Berlekamp.B2Machine
end
