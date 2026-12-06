/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_3_1
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_3_2

/-! The SFD loop printed on PDF page 546. The two loops use an explicit fuel
bound from the degree of the remainder. An inner step may leave the degree
of g unchanged even as it removes a positive-degree factor from f. -/
@[expose] public section
open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch20.SFD

structure State (F : Type*) [Field F] where
  remainder : F[X]
  multiplicityScale : ℕ
  entries : List (F[X] × ℕ)

structure InnerState (F : Type*) [Field F] extends State F where
  divisor : F[X]
  index : ℕ

noncomputable def innerStep {F : Type*} [Field F] [DecidableEq F]
    (state : InnerState F) : InnerState F :=
  let remainder := state.remainder / state.divisor
  let nextDivisor := monicGCD remainder state.divisor
  let factor := state.divisor / nextDivisor
  let entries := if factor = 1 then state.entries
    else state.entries ++ [(factor, state.index * state.multiplicityScale)]
  ⟨⟨remainder, state.multiplicityScale, entries⟩, nextDivisor, state.index + 1⟩

noncomputable def innerRun {F : Type*} [Field F] [DecidableEq F] :
    ℕ → InnerState F → InnerState F
  | 0, state => state
  | fuel + 1, state =>
    if state.divisor = 1 then state else innerRun fuel (innerStep state)

noncomputable def outerStep {F : Type*} [Field F] [DecidableEq F]
    (p w : ℕ) (state : State F) : State F :=
  let f := state.remainder
  let g := f / monicGCD f f.derivative
  let result := innerRun (f.natDegree + 1) ⟨state, g, 1⟩
  if result.remainder = 1 then result.toState
  else ⟨finitePthRoot p w result.remainder, p * result.multiplicityScale, result.entries⟩

noncomputable def outerRun {F : Type*} [Field F] [DecidableEq F] (p w : ℕ) :
    ℕ → State F → State F
  | 0, state => state
  | fuel + 1, state =>
    if state.remainder = 1 then state else outerRun p w fuel (outerStep p w state)

noncomputable def sourceRun {F : Type*} [Field F] [DecidableEq F]
    (p w : ℕ) (f : F[X]) : State F := outerRun p w (f.natDegree + 1) ⟨f, 1, []⟩


open UniqueFactorizationMonoid
open scoped Classical

variable {F : Type*} [Field F] [DecidableEq F]

private noncomputable def mult (f q : F[X]) : ℕ := (normalizedFactors f).count q

private theorem divided_exactly (a b : F[X]) (hb : b ≠ 0) (h : b ∣ a) :
    b * (a / b) = a :=
  EuclideanDomain.mul_div_cancel' hb h

private theorem source_gcd_eq (a b : F[X]) (h : a ≠ 0 ∨ b ≠ 0) :
    monicGCD a b = gcd a b := by
  let d := EuclideanDomain.gcd a b
  have hd : d ≠ 0 := by
    intro z
    rcases h with ha | hb
    · exact ha (zero_dvd_iff.mp (z ▸ EuclideanDomain.gcd_dvd_left a b))
    · exact hb (zero_dvd_iff.mp (z ▸ EuclideanDomain.gcd_dvd_right a b))
  change d * C d.leadingCoeff⁻¹ = gcd a b
  rw [← show normalize d = d * C d.leadingCoeff⁻¹ by
    rw [normalize_apply, Polynomial.coe_normUnit_of_ne_zero hd]]
  apply dvd_antisymm_of_normalize_eq (normalize_idem _) (normalize_gcd _ _)
  · exact normalize_dvd_iff.mpr
      (dvd_gcd (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b))
  · exact dvd_normalize_iff.mpr
      (EuclideanDomain.dvd_gcd (gcd_dvd_left a b) (gcd_dvd_right a b))

private theorem gcd_monic (a b : F[X]) (ha : a ≠ 0) : (gcd a b).Monic := by
  have h : gcd a b ≠ 0 := fun z => ha (zero_dvd_iff.mp (z ▸ gcd_dvd_left a b))
  exact (Polynomial.normalize_eq_self_iff_monic h).mp (normalize_gcd a b)

private theorem quotient_monic {a b : F[X]} (aM : a.Monic) (bM : b.Monic) (h : b ∣ a) :
    (a / b).Monic :=
  bM.of_mul_monic_left (by rw [divided_exactly a b bM.ne_zero h]; exact aM)

private theorem dvd_iff_mult_pos {f q : F[X]} (hf : f ≠ 0) (hq : Irreducible q) (qm : q.Monic) :
    q ∣ f ↔ 0 < mult f q := by
  unfold mult
  rw [Multiset.count_pos, Polynomial.mem_normalizedFactors_iff hf]
  simp [hq,qm]

private theorem mult_mul (a b q : F[X]) (ha : a ≠ 0) (hb : b ≠ 0) :
    mult (a * b) q = mult a q + mult b q := by
  unfold mult
  rw [normalizedFactors_mul ha hb, Multiset.count_add]

private theorem mult_squarefree {g q : F[X]} (hg : g ≠ 0) (sf : Squarefree g)
    (hq : Irreducible q) (qm : q.Monic) :
    mult g q = (if q ∣ g then 1 else 0) := by
  by_cases dv : q ∣ g
  · rw [if_pos dv]
    have hm := Multiset.count_pos.mp ((dvd_iff_mult_pos hg hq qm).mp dv)
    exact Multiset.count_eq_one_of_mem ((squarefree_iff_nodup_normalizedFactors hg).mp sf) hm
  · rw [if_neg dv]
    exact Nat.eq_zero_of_not_pos (fun h => dv ((dvd_iff_mult_pos hg hq qm).mpr h))

/-- The previously emitted powers and the current residual still multiply to
the input. The residual is coprime to every factor already emitted. -/
structure OuterCorrect (orig : F[X]) (t : State F) : Prop where
  monic : t.remainder.Monic
  scale_pos : 0 < t.multiplicityScale
  entries_ok : ∀ z ∈ t.entries, z.1.Monic ∧ z.1 ≠ 1 ∧ Squarefree z.1 ∧ 0 < z.2
  pairwise : t.entries.Pairwise (fun a b => IsCoprime a.1 b.1 ∧ a.2 ≠ b.2)
  separated : ∀ z ∈ t.entries, IsCoprime z.1 t.remainder
  fresh : t.remainder ≠ 1 → ∀ z ∈ t.entries, ¬ t.multiplicityScale ∣ z.2
  reconstruct : (t.entries.map (fun z => z.1^z.2)).prod * t.remainder^t.multiplicityScale = orig

/-- The remaining multiplicity of a selected irreducible is its initial
multiplicity minus the number of completed passes. The divisor in the loop
keeps exactly the selected irreducibles with positive remaining multiplicity. -/
private structure InnerCorrect (orig initial : F[X]) (p : ℕ) (t : InnerState F) : Prop where
  monic : t.remainder.Monic
  divisorMonic : t.divisor.Monic
  divisorSquarefree : Squarefree t.divisor
  divides : t.divisor ∣ t.remainder
  index_pos : 0 < t.index
  scale_pos : 0 < t.multiplicityScale
  entries_ok : ∀ z ∈ t.entries, z.1.Monic ∧ z.1 ≠ 1 ∧ Squarefree z.1 ∧ 0 < z.2
  pairwise : t.entries.Pairwise (fun a b => IsCoprime a.1 b.1 ∧ a.2 ≠ b.2)
  separated : ∀ z ∈ t.entries, IsCoprime z.1 t.remainder
  earlier : ∀ z ∈ t.entries, t.multiplicityScale ∣ z.2 → z.2 < t.index*t.multiplicityScale
  fresh : ∀ z ∈ t.entries, ¬ (p*t.multiplicityScale) ∣ z.2
  support : ∀ q : F[X], Irreducible q → q.Monic →
    (q ∣ t.divisor ↔ mult initial q % p ≠ 0 ∧ q ∣ t.remainder)
  counts : ∀ q : F[X], Irreducible q → q.Monic →
    mult t.remainder q = if mult initial q % p ≠ 0 then mult initial q - (t.index-1)
      else mult initial q
  reconstruct : (t.entries.map (fun z => z.1^z.2)).prod * t.remainder^t.multiplicityScale *
    t.divisor^((t.index-1)*t.multiplicityScale) = orig

private theorem monic_irr_dvd {f : F[X]} (m : f.Monic) (nf : f ≠ 1) :
    ∃ q : F[X], Irreducible q ∧ q.Monic ∧ q ∣ f := by
  have hne : normalizedFactors f ≠ 0 := fun h =>
    nf (m.eq_one_of_isUnit ((normalizedFactors_eq_zero_iff m.ne_zero).mp h))
  obtain ⟨q,hq⟩ := Multiset.exists_mem_of_ne_zero hne
  exact ⟨q,(Polynomial.mem_normalizedFactors_iff m.ne_zero).mp hq⟩

private theorem inner_preserves {orig initial : F[X]} {p : ℕ} {t : InnerState F}
    (inv : InnerCorrect orig initial p t) :
    InnerCorrect orig initial p (innerStep t) ∧
      (innerStep t).remainder.natDegree + t.divisor.natDegree = t.remainder.natDegree ∧
      (innerStep t).multiplicityScale = t.multiplicityScale := by
  let a := t.remainder / t.divisor
  let b := gcd a t.divisor
  let c := t.divisor / b
  let k := t.index
  let s := t.multiplicityScale
  let added : List (F[X] × ℕ) := if c=1 then [] else [(c,k*s)]
  have aM : a.Monic := quotient_monic inv.monic inv.divisorMonic inv.divides
  have bM : b.Monic := gcd_monic _ _ aM.ne_zero
  have bd : b ∣ t.divisor := gcd_dvd_right _ _
  have ba : b ∣ a := gcd_dvd_left _ _
  have cM : c.Monic := quotient_monic inv.divisorMonic bM bd
  have prod_a : t.divisor*a=t.remainder :=
    divided_exactly _ _ inv.divisorMonic.ne_zero inv.divides
  have prod_b : b*c=t.divisor :=
    divided_exactly _ _ bM.ne_zero bd
  have ad : a ∣ t.remainder := prod_a ▸ dvd_mul_left a t.divisor
  have cd : c ∣ t.divisor := prod_b ▸ dvd_mul_left c b
  have sf : Squarefree (b*c) := prod_b.symm ▸ inv.divisorSquarefree
  have cop : IsCoprime c a := by
    apply IsRelPrime.isCoprime
    intro x xc xa
    have xb : x ∣ b := dvd_gcd xa (xc.trans cd)
    exact (IsRelPrime.of_squarefree_mul sf) xb xc
  have deg : a.natDegree + t.divisor.natDegree = t.remainder.natDegree := by
    rw [← prod_a,natDegree_mul inv.divisorMonic.ne_zero aM.ne_zero,Nat.add_comm]
  have rep : innerStep t = ⟨⟨a,s,t.entries++added⟩,b,k+1⟩ := by
    unfold innerStep
    dsimp only
    rw [show monicGCD (t.remainder/t.divisor) t.divisor=b from source_gcd_eq _ _ (.inl aM.ne_zero)]
    by_cases h : c=1 <;> simp [a,b,c,s,k,added,h]
  have scales : 0<s := inv.scale_pos
  have index_pos : 0<k := inv.index_pos
  have new_product : (added.map (fun z => z.1^z.2)).prod = c^(k*s) := by
    by_cases h : c=1 <;> simp [added,h]
  have member_added (z : F[X] × ℕ) (hz : z∈added) : z=(c,k*s) ∧ c≠1 := by
    by_cases h : c=1 <;> simp_all [added]
  have selected (q : F[X]) (iq : Irreducible q) (mq : q.Monic) :
      (q ∣ b ↔ mult initial q % p ≠ 0 ∧ q ∣ a) := by
    change q ∣ gcd a t.divisor ↔ _
    rw [dvd_gcd_iff,inv.support q iq mq]
    constructor
    · exact fun h => ⟨h.2.1,h.1⟩
    · exact fun h => ⟨h.2,h.1,h.2.trans ad⟩
  have count_sum (q : F[X]) :
      mult t.remainder q = mult t.divisor q + mult a q := by
    conv_lhs => rw [← prod_a]
    exact mult_mul _ _ _ inv.divisorMonic.ne_zero aM.ne_zero
  have new_index (nc : c≠1) : k % p ≠ 0 := by
    obtain ⟨q,iq,mq,qc⟩ := monic_irr_dvd cM nc
    have qg := qc.trans cd
    have ns := ((inv.support q iq mq).mp qg).1
    have qna : ¬ q ∣ a :=
      fun ha => iq.not_isUnit (cop.isUnit_of_dvd' qc ha)
    have at_a : mult a q = 0 :=
      Nat.eq_zero_of_not_pos (fun h => qna ((dvd_iff_mult_pos aM.ne_zero iq mq).mpr h))
    have at_g : mult t.divisor q = 1 := by
      simpa [qg] using mult_squarefree inv.divisorMonic.ne_zero inv.divisorSquarefree iq mq
    have at_r : mult t.remainder q = mult initial q - (k-1) := by
      simpa [ns,k] using inv.counts q iq mq
    have eq := count_sum q
    rw [at_a,at_g,at_r] at eq
    have eqk : mult initial q = k := by omega
    rwa [eqk] at ns
  rw [rep]
  refine ⟨⟨aM,bM,sf.of_mul_left,ba,Nat.succ_pos k,scales,?_,?_,?_,?_,?_,selected,?_,?_⟩,deg,rfl⟩
  · intro z hz
    rcases List.mem_append.mp hz with old | new
    · exact inv.entries_ok z old
    · obtain ⟨rfl,hc⟩ := member_added z new
      exact ⟨cM,hc,sf.of_mul_right,Nat.mul_pos index_pos scales⟩
  · change (t.entries++added).Pairwise _
    rw [List.pairwise_append]
    refine ⟨inv.pairwise,?_,?_⟩
    · by_cases h : c=1 <;> simp [added,h]
    · intro x hx y hy
      obtain ⟨rfl,_⟩ := member_added y hy
      refine ⟨(inv.separated x hx).of_isCoprime_of_dvd_right (cd.trans inv.divides),?_⟩
      intro e
      have hsd : s∣x.2 := e ▸ dvd_mul_left s k
      exact (ne_of_lt (inv.earlier x hx hsd)) e
  · intro z hz
    rcases List.mem_append.mp hz with old | new
    · exact (inv.separated z old).of_isCoprime_of_dvd_right ad
    · obtain ⟨rfl,_⟩ := member_added z new
      exact cop
  · intro z hz hzsc
    rcases List.mem_append.mp hz with old | new
    · exact lt_trans (inv.earlier z old hzsc) (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) scales)
    · obtain ⟨rfl,_⟩ := member_added z new
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) scales
  · intro z hz hdiv
    rcases List.mem_append.mp hz with old | new
    · exact inv.fresh z old hdiv
    · obtain ⟨rfl,hc⟩ := member_added z new
      exact new_index hc (Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_of_mul_dvd_mul_right scales hdiv))
  · intro q iq mq
    change mult a q = if mult initial q % p ≠ 0 then mult initial q - (k+1-1)
      else mult initial q
    have su := count_sum q
    have rcount := inv.counts q iq mq
    change mult t.remainder q = (if mult initial q % p ≠ 0 then mult initial q - (k-1)
      else mult initial q) at rcount
    have gcount := mult_squarefree inv.divisorMonic.ne_zero inv.divisorSquarefree iq mq
    rw [gcount, inv.support q iq mq, dvd_iff_mult_pos inv.monic.ne_zero iq mq] at su
    split_ifs at su rcount ⊢ <;> omega
  · change (List.map (fun z : F[X] × ℕ => z.1^z.2) (t.entries++added)).prod *
      a^s * b^((k+1-1)*s) = orig
    rw [List.map_append,List.prod_append,new_product,Nat.add_sub_cancel]
    have index_count : k*s = s + (k-1)*s := by
      calc k*s = ((k-1)+1)*s := by congr 1; omega
           _ = _ := by rw [Nat.add_mul,one_mul,add_comm]
    calc
      _ = (t.entries.map (fun z => z.1^z.2)).prod *
          a^s * (b*c)^(k*s) := by rw [mul_pow]; ring
      _ = (t.entries.map (fun z => z.1^z.2)).prod *
          (t.divisor*a)^s * t.divisor^((k-1)*s) := by
        rw [prod_b,show t.divisor^(k*s) = t.divisor^s * t.divisor^((k-1)*s) by
          rw [←pow_add,←index_count],mul_pow]
        ring
      _ = orig := by rw [prod_a]; exact inv.reconstruct


private theorem inner_correct {orig initial : F[X]} {p : ℕ}
    (fuel : ℕ) (t : InnerState F) (inv : InnerCorrect orig initial p t)
    (enough : t.remainder.natDegree < fuel) :
    let u := innerRun fuel t
    u.divisor = 1 ∧ InnerCorrect orig initial p u ∧
      u.remainder.natDegree ≤ t.remainder.natDegree ∧
      u.multiplicityScale = t.multiplicityScale := by
  induction fuel generalizing t with
  | zero => omega
  | succ fuel ih =>
    rw [innerRun]
    by_cases e : t.divisor=1
    · rw [if_pos e]
      exact ⟨e,inv,le_rfl,rfl⟩
    · rw [if_neg e]
      obtain ⟨inv',deg,sc⟩ := inner_preserves inv
      have pos : 0<t.divisor.natDegree := by
        by_contra h
        exact e (eq_one_of_monic_natDegree_zero inv.divisorMonic (by omega))
      obtain ⟨done,h,le,eq⟩ := ih (innerStep t) inv' (by omega)
      exact ⟨done,h,le.trans (by omega),eq.trans sc⟩

private theorem inner_start {orig : F[X]} (p : ℕ) [Fintype F] [Fact p.Prime] [CharP F p]
    (t : State F) (inv : OuterCorrect orig t) (hne : t.remainder ≠ 1) :
    InnerCorrect orig t.remainder p
      ⟨t, t.remainder / monicGCD t.remainder t.remainder.derivative, 1⟩ := by
  let f := t.remainder
  let g := f / monicGCD f f.derivative
  have deg : 0<f.natDegree :=
    Nat.pos_of_ne_zero (fun h => hne (eq_one_of_monic_natDegree_zero inv.monic h))
  have gEq : g=sfdPart p f := div_gcd_derivative_eq_sfdPart inv.monic deg
  have dm : (monicGCD f f.derivative).Monic := by
    rw [source_gcd_eq _ _ (.inl inv.monic.ne_zero)]
    exact gcd_monic _ _ inv.monic.ne_zero
  have dd : monicGCD f f.derivative ∣ f := by
    rw [source_gcd_eq _ _ (.inl inv.monic.ne_zero)]
    exact gcd_dvd_left _ _
  have gm : g.Monic := quotient_monic inv.monic dm dd
  have dg : g∣f := divided_exactly f _ dm.ne_zero dd ▸ dvd_mul_left g _
  have gsf : Squarefree g := by rw [gEq]; exact squarefree_sfdPart inv.monic
  refine ⟨inv.monic,gm,gsf,dg,Nat.succ_pos 0,inv.scale_pos,
    inv.entries_ok,inv.pairwise,inv.separated,?_,?_,?_,?_,?_⟩
  · intro z hz sc
    exact False.elim ((inv.fresh hne z hz) sc)
  · intro z hz hd
    exact (inv.fresh hne z hz) ((dvd_mul_left t.multiplicityScale p).trans hd)
  · intro q iq mq
    change q∣g ↔ mult f q % p ≠ 0 ∧ q∣f
    have iffMem := dvd_iff_mult_pos gm.ne_zero iq mq
    unfold mult at iffMem
    rw [Multiset.count_pos,gEq,mem_factors_sfdPart inv.monic] at iffMem
    simp only [iq,mq,true_and] at iffMem
    constructor
    · intro H
      exact ⟨iffMem.mp (gEq ▸ H),H.trans dg⟩
    · intro H
      rw [gEq]
      exact iffMem.mpr H.1
  · intro q _ _
    simp
  · simpa using inv.reconstruct

private theorem inner_terminal_gcd {orig initial : F[X]} (p : ℕ)
    [Fintype F] [Fact p.Prime] [CharP F p] (t : InnerState F)
    (inv : InnerCorrect orig initial p t) (done : t.divisor=1) (hne : t.remainder ≠ 1) :
    monicGCD t.remainder t.remainder.derivative = t.remainder := by
  let f := t.remainder
  have all (q : F[X]) (iq : Irreducible q) (mq : q.Monic) : mult f q % p = 0 := by
    by_cases ns : mult initial q % p ≠ 0
    · have z : ¬ q∣f := by
        intro df
        have dg := (inv.support q iq mq).mpr ⟨ns,df⟩
        rw [done] at dg
        exact iq.not_isUnit (isUnit_iff_dvd_one.mpr dg)
      have zz : mult f q=0 :=
        Nat.eq_zero_of_not_pos (fun h => z ((dvd_iff_mult_pos inv.monic.ne_zero iq mq).mpr h))
      simp [zz]
    · have eq := inv.counts q iq mq
      simp [ns] at eq
      change mult f q % p = 0
      rw [show mult f q=mult initial q from eq]
      exact not_not.mp ns
  have part : sfdPart p f = 1 := by
    unfold sfdPart
    have empty : ((normalizedFactors f).toFinset.filter
        (fun q => (normalizedFactors f).count q % p ≠ 0)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q mem
      rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff inv.monic.ne_zero] at mem
      exact mem.2 (all q mem.1.1 mem.1.2.1)
    rw [empty,Finset.prod_empty]
  have deg : 0<f.natDegree :=
    Nat.pos_of_ne_zero (fun h => hne (eq_one_of_monic_natDegree_zero inv.monic h))
  have quotient : f / monicGCD f f.derivative = 1 :=
    (div_gcd_derivative_eq_sfdPart inv.monic deg).trans part
  have dm : (monicGCD f f.derivative).Monic := by
    rw [source_gcd_eq _ _ (.inl inv.monic.ne_zero)]
    exact gcd_monic _ _ inv.monic.ne_zero
  have dvdF : monicGCD f f.derivative ∣ f := by
    rw [source_gcd_eq _ _ (.inl inv.monic.ne_zero)]
    exact gcd_dvd_left _ _
  have eq := divided_exactly f _ dm.ne_zero dvdF
  rwa [quotient,mul_one] at eq

private theorem outer_preserves {orig : F[X]} [Fintype F] (p w : ℕ) [CharP F p]
    (hp : p.Prime) (hw : 0<w) (hq : Fintype.card F=p^w)
    (t : State F) (inv : OuterCorrect orig t) (hne : t.remainder ≠ 1) :
    OuterCorrect orig (outerStep p w t) ∧
      (outerStep p w t).remainder.natDegree < t.remainder.natDegree ∧
      p * (outerStep p w t).remainder.natDegree ≤ t.remainder.natDegree := by
  letI : Fact p.Prime := ⟨hp⟩
  let f := t.remainder
  let init : InnerState F := ⟨t, f / monicGCD f f.derivative, 1⟩
  let u := innerRun (f.natDegree+1) init
  obtain ⟨done,ic,leDeg,_⟩ := inner_correct (f.natDegree+1) init
    (inner_start p t inv hne) (by change f.natDegree < f.natDegree+1; omega)
  have prod : (u.entries.map (fun z => z.1^z.2)).prod * u.remainder^u.multiplicityScale = orig := by
    simpa only [done,one_pow,mul_one] using ic.reconstruct
  have peq : outerStep p w t = if u.remainder=1 then u.toState else
      ⟨finitePthRoot p w u.remainder,p*u.multiplicityScale,u.entries⟩ := rfl
  rw [peq]
  by_cases one : u.remainder=1
  · rw [if_pos one]
    refine ⟨⟨ic.monic,ic.scale_pos,ic.entries_ok,ic.pairwise,ic.separated,?_,prod⟩,?_,?_⟩
    · intro hn
      exact False.elim (hn one)
    · change u.remainder.natDegree < f.natDegree
      rw [one,natDegree_one]
      exact Nat.pos_of_ne_zero (fun h => hne (eq_one_of_monic_natDegree_zero inv.monic h))
    · simp [one]
  · rw [if_neg one]
    let r := finitePthRoot p w u.remainder
    have uPos : 0<u.remainder.natDegree :=
      Nat.pos_of_ne_zero (fun h => one (eq_one_of_monic_natDegree_zero ic.monic h))
    have rootpow : r^p=u.remainder := EdFComplexity.gcdDerivative_eq_self_eq_sfdPthRoot_pow
      p w hp hw hq u.remainder ic.monic uPos (inner_terminal_gcd p u ic done one)
    have rMonic : r.Monic := by
      have lead : r.leadingCoeff ^ p = 1 := by
        rw [← leadingCoeff_pow,rootpow,ic.monic.leadingCoeff]
      have exp : p*p^(w-1)=p^w := by
        rw [mul_comm,← pow_succ,Nat.sub_add_cancel hw]
      have ident : (r.leadingCoeff ^ p) ^ (p^(w-1)) = (1 : F) := by rw [lead,one_pow]
      rw [← pow_mul,exp,← hq, FiniteField.pow_card] at ident
      exact ident
    refine ⟨⟨rMonic,Nat.mul_pos hp.pos ic.scale_pos,ic.entries_ok,ic.pairwise,?_,
      fun _ => ic.fresh,?_⟩,?_,?_⟩
    · intro z hz
      have rd : r∣u.remainder := by
        rw [← rootpow]
        exact dvd_pow_self _ hp.ne_zero
      exact (ic.separated z hz).of_isCoprime_of_dvd_right rd
    · change (u.entries.map (fun z => z.1^z.2)).prod * r^(p*u.multiplicityScale) = orig
      rw [pow_mul,rootpow]
      exact prod
    · change r.natDegree < f.natDegree
      change u.remainder.natDegree ≤ f.natDegree at leDeg
      have eq : u.remainder.natDegree = p*r.natDegree := by rw [← rootpow,natDegree_pow]
      have hp2 := hp.two_le
      have rd : 0 < r.natDegree := by
        by_contra hz
        rw [show r.natDegree=0 by omega,Nat.mul_zero] at eq
        omega
      have hlt : r.natDegree < p*r.natDegree := by
        simpa using Nat.mul_lt_mul_of_pos_right (show 1<p by omega) rd
      exact hlt.trans_le (eq ▸ leDeg)
    · change p * r.natDegree ≤ f.natDegree
      have eq : u.remainder.natDegree = p * r.natDegree := by rw [← rootpow, natDegree_pow]
      exact eq ▸ leDeg

private theorem outer_correct {orig : F[X]} [Fintype F] (p w : ℕ) [CharP F p]
    (hp : p.Prime) (hw : 0<w) (hq : Fintype.card F=p^w)
    (fuel : ℕ) (t : State F) (inv : OuterCorrect orig t)
    (enough : t.remainder.natDegree < fuel) :
    let u := outerRun p w fuel t
    u.remainder = 1 ∧ squarefreeDecomposition orig u.entries := by
  induction fuel generalizing t with
  | zero => omega
  | succ fuel ih =>
    rw [outerRun]
    by_cases e : t.remainder=1
    · rw [if_pos e]
      refine ⟨e,inv.entries_ok,inv.pairwise,?_⟩
      simpa only [e,one_pow,mul_one] using inv.reconstruct
    · rw [if_neg e]
      obtain ⟨good,deg,_⟩ := outer_preserves p w hp hw hq t inv e
      exact ih _ good (by omega)

theorem source_run_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p w : ℕ) [CharP F p] (hp : p.Prime) (hw : 0 < w)
    (hq : Fintype.card F = p ^ w) (f : F[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    (sourceRun p w f).remainder = 1 ∧
      squarefreeDecomposition f (sourceRun p w f).entries := by
  let t : State F := ⟨f,1,[]⟩
  have inv : OuterCorrect f t := by
    refine ⟨hf,Nat.succ_pos 0,?_,?_,?_,?_,?_⟩ <;> simp [t]
  exact outer_correct p w hp hw hq (f.natDegree+1) t inv (by change f.natDegree < f.natDegree+1; omega)

/-- Degree at the beginning of each executed outer phase, optionally ending
with degree zero when the residue has become the unit. -/
noncomputable def outerDegrees (p w : ℕ) : ℕ → State F → List ℕ
  | 0, _ => []
  | fuel + 1, t => t.remainder.natDegree ::
    if t.remainder = 1 then [] else outerDegrees p w fuel (outerStep p w t)

private theorem outerDegrees_chain {orig : F[X]} [Fintype F] (p w : ℕ) [CharP F p]
    (hp : p.Prime) (hw : 0 < w) (hq : Fintype.card F = p ^ w)
    (fuel : ℕ) (t : State F) (inv : OuterCorrect orig t) :
    (outerDegrees p w fuel t).IsChain (fun n m => p * m ≤ n) := by
  induction fuel generalizing t with
  | zero => simp [outerDegrees]
  | succ fuel ih =>
      rw [outerDegrees]
      by_cases done : t.remainder = 1
      · simp [done]
      · rw [if_neg done]
        obtain ⟨correct, _, shrink⟩ := outer_preserves p w hp hw hq t inv done
        cases fuel with
        | zero => simp [outerDegrees]
        | succ ticks =>
            apply List.isChain_cons_cons.mpr
            exact ⟨shrink, ih (outerStep p w t) correct⟩

/-- The actual mathematical SFD loop starts at the given input degree and
shrinks by its characteristic at each new phase. -/
theorem source_degree_chain [Fintype F] (p w : ℕ) [CharP F p]
    (hp : p.Prime) (hw : 0 < w) (hq : Fintype.card F = p ^ w)
    (f : F[X]) (hm : f.Monic) :
    let degrees := outerDegrees p w (f.natDegree + 1) ⟨f, 1, []⟩
    degrees = f.natDegree :: degrees.tail ∧
      degrees.IsChain (fun n m => p * m ≤ n) := by
  let initial : State F := ⟨f, 1, []⟩
  have inv : OuterCorrect f initial := by
    refine ⟨hm, Nat.succ_pos 0, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [initial]
  exact ⟨rfl, outerDegrees_chain p w hp hw hq (f.natDegree + 1) initial inv⟩

/-- A finite field program implements the actual list computed by the SFD loop. -/
theorem source_run_field_program :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F]
        (p w : ℕ) [CharP F p] (f : F[X]),
        p.Prime → 0 < w → Fintype.card F = p ^ w → f.Monic → 0 < f.natDegree →
        ∃ out : FieldRAM.Output F,
          factorizationOutput out (sourceRun p w f).entries ∧
          squarefreeDecomposition f (sourceRun p w f).entries ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [p,w] [f]) out
            (C * (f.natDegree^2 + (f.natDegree*(w-1)*Nat.size p+p-1)/p))
            (C * (f.natDegree+1)^2) := by sorry

end ANTLocal.Ch20.SFD

namespace EdFComplexity
open ANTLocal.Ch20

/-- The corrected SFD output satisfies the chapter's decomposition predicate. -/
theorem squarefreeDecomp_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p w : ℕ) [CharP F p] (hp : p.Prime) (hw : 0 < w)
    (hq : Fintype.card F = p ^ w) (f : F[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    squarefreeDecomposition f (SFD.sourceRun p w f).entries :=
  (SFD.source_run_correct p w hp hw hq f hf hdeg).2

end EdFComplexity

@[expose] public section
open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch20.SFD

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Repeat a physical phase of SFD on the same tape and clock. The
debit uses the actual charged counter at the two checkpoints; it
telescopes even when one block takes several hundred instructions. -/
theorem replaySourceRun (code : FieldRAM.Program) (input : FieldRAM.Input F)
    (p w : ℕ) [CharP F p] (hp : p.Prime) (hw : 0 < w)
    (hq : Fintype.card F=p^w) (f : F[X]) (hf : f.Monic)
    (ready : FieldRAM.State F → State F → Prop) (potential : ℕ → ℕ)
    (start : ℕ) (boot : ready (FieldRAM.run code input start) ⟨f,1,[]⟩)
    (phase : ∀ (time : ℕ) (t : State F), OuterCorrect f t →
      t.remainder.natDegree ≤ f.natDegree → t.remainder ≠ 1 →
      ready (FieldRAM.run code input time) t →
      ∃ ticks, let u := outerStep p w t
        ready (FieldRAM.run code input (time+ticks)) u ∧
        (FieldRAM.run code input (time+ticks)).fieldOps + potential u.remainder.natDegree ≤
          (FieldRAM.run code input time).fieldOps + potential t.remainder.natDegree) :
    ∃ ticks, let u := sourceRun p w f
      ready (FieldRAM.run code input (start+ticks)) u ∧
      (FieldRAM.run code input (start+ticks)).fieldOps ≤
        (FieldRAM.run code input start).fieldOps + potential f.natDegree ∧
      u.remainder=1 ∧ squarefreeDecomposition f u.entries := by
  classical
  let t0 : State F := ⟨f,1,[]⟩
  have init : OuterCorrect f t0 := by
    refine ⟨hf,Nat.succ_pos 0,?_,?_,?_,?_,?_⟩ <;> simp [t0]
  have replay (fuel time : ℕ) (t : State F) (inv : OuterCorrect f t)
      (enough : t.remainder.natDegree < fuel)
      (degree : t.remainder.natDegree ≤ f.natDegree)
      (placed : ready (FieldRAM.run code input time) t) :
      ∃ ticks, let u := outerRun p w fuel t
        ready (FieldRAM.run code input (time+ticks)) u ∧
        (FieldRAM.run code input (time+ticks)).fieldOps + potential u.remainder.natDegree ≤
          (FieldRAM.run code input time).fieldOps + potential t.remainder.natDegree := by
    induction fuel generalizing time t with
    | zero => omega
    | succ fuel ih =>
      rw [outerRun]
      by_cases done : t.remainder=1
      · rw [if_pos done]
        exact ⟨0,placed,le_rfl⟩
      · rw [if_neg done]
        let u := outerStep p w t
        obtain ⟨good,smaller,_⟩ := outer_preserves p w hp hw hq t inv done
        obtain ⟨s,entered,charge⟩ := phase time t inv degree done placed
        change u.remainder.natDegree < t.remainder.natDegree at smaller
        obtain ⟨k,finished,charged⟩ :=
          ih (time+s) u good (by omega) (smaller.le.trans degree) entered
        refine ⟨s+k,?_⟩
        simpa only [← Nat.add_assoc] using And.intro finished (charged.trans charge)
  obtain ⟨ticks,ready',budget⟩ :=
    replay (f.natDegree+1) start t0 init (by change f.natDegree < f.natDegree+1; omega) le_rfl boot
  obtain ⟨done,spec⟩ := outer_correct p w hp hw hq (f.natDegree+1) t0 init
    (by change f.natDegree<f.natDegree+1; omega)
  refine ⟨ticks,ready',?_,done,spec⟩
  exact (Nat.le_add_right _ _).trans budget

end ANTLocal.Ch20.SFD
end

#print axioms ANTLocal.Ch20.SFD.replaySourceRun

@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.SFD

variable {F : Type*} [Field F] [DecidableEq F]

/-- The algebraic data used by an executable inner pass. -/
structure PeelAdmissible (t : InnerState F) : Prop where
  remainderMonic : t.remainder.Monic
  divisorMonic : t.divisor.Monic
  divisorDvd : t.divisor ∣ t.remainder
  divisorSquarefree : Squarefree t.divisor

theorem PeelAdmissible.next {t : InnerState F} (h : PeelAdmissible t) :
    PeelAdmissible (innerStep t) ∧
      (innerStep t).remainder.natDegree+t.divisor.natDegree=t.remainder.natDegree := by
  let q := t.remainder / t.divisor
  have qm : q.Monic := quotient_monic h.remainderMonic h.divisorMonic h.divisorDvd
  let g := gcd q t.divisor
  have eq : (innerStep t).divisor=g := by
    change monicGCD q t.divisor = gcd q t.divisor
    exact source_gcd_eq _ _ (.inl qm.ne_zero)
  have qr : (innerStep t).remainder=q := rfl
  have prod : t.divisor*q=t.remainder :=
    divided_exactly _ _ h.divisorMonic.ne_zero h.divisorDvd
  constructor
  · refine ⟨qm,?_,?_,?_⟩
    · rw [eq]
      exact gcd_monic _ _ qm.ne_zero
    · rw [eq,qr]
      exact gcd_dvd_left _ _
    · intro a ha
      apply h.divisorSquarefree a
      rw [eq] at ha
      exact dvd_trans ha (gcd_dvd_right q t.divisor)
  · rw [qr,←prod,natDegree_mul h.divisorMonic.ne_zero qm.ne_zero,Nat.add_comm]

/-- A physically certified inner pass can be replayed until the divisor is
one, without restarting the tape. The sum of divisor degrees is bounded by
the initial remainder degree, including repeated factors. -/
theorem replayInnerRun (code : FieldRAM.Program) (input : FieldRAM.Input F)
    (N C : ℕ) (ready : FieldRAM.State F → InnerState F → Prop)
    (t : InnerState F) (inv : PeelAdmissible t) (cap : t.remainder.natDegree ≤ N)
    (start : ℕ) (boot : ready (FieldRAM.run code input start) t)
    (step : ∀ (time : ℕ) (x : InnerState F), PeelAdmissible x →
      x.remainder.natDegree ≤ N → x.divisor ≠ 1 →
      ready (FieldRAM.run code input time) x →
      ∃ ticks,
        ready (FieldRAM.run code input (time+ticks)) (innerStep x) ∧
        (FieldRAM.run code input (time+ticks)).fieldOps ≤
          (FieldRAM.run code input time).fieldOps+C*N*x.divisor.natDegree) :
    ∃ ticks, let u := innerRun (t.remainder.natDegree+1) t
      ready (FieldRAM.run code input (start+ticks)) u ∧
      u.divisor=1 ∧ PeelAdmissible u ∧
      (FieldRAM.run code input (start+ticks)).fieldOps+C*N*u.remainder.natDegree ≤
        (FieldRAM.run code input start).fieldOps+C*N*t.remainder.natDegree := by
  have smaller (fuel time : ℕ) (x : InnerState F) (good : PeelAdmissible x)
      (enough : x.remainder.natDegree < fuel) (space : x.remainder.natDegree ≤ N)
      (begins : ready (FieldRAM.run code input time) x) :
      ∃ ticks, let u := innerRun fuel x
        ready (FieldRAM.run code input (time+ticks)) u ∧
        u.divisor=1 ∧ PeelAdmissible u ∧
        (FieldRAM.run code input (time+ticks)).fieldOps+C*N*u.remainder.natDegree ≤
          (FieldRAM.run code input time).fieldOps+C*N*x.remainder.natDegree := by
    induction fuel generalizing time x with
    | zero => omega
    | succ fuel ih =>
      rw [innerRun]
      by_cases done : x.divisor=1
      · rw [if_pos done]
        exact ⟨0,begins,done,good,le_rfl⟩
      · rw [if_neg done]
        have positive : 0 < x.divisor.natDegree := by
          apply Nat.pos_of_ne_zero
          exact fun h ↦ done (eq_one_of_monic_natDegree_zero good.divisorMonic h)
        obtain ⟨stepGood, degrees⟩ := good.next
        obtain ⟨s,placed,ops⟩ := step time x good space done begins
        obtain ⟨k,ending,one,ok,tail⟩ := ih (time+s) (innerStep x) stepGood (by omega)
          (by omega) placed
        refine ⟨s+k,?_⟩
        simp only [← Nat.add_assoc]
        refine ⟨ending,one,ok,tail.trans ?_⟩
        have ops' := Nat.add_le_add_right ops (C*N*(innerStep x).remainder.natDegree)
        rw [← degrees,Nat.mul_add,Nat.add_left_comm] at *
        omega
  exact smaller _ _ _ inv (Nat.lt_succ_self _) cap boot

end ANTLocal.Ch20.SFD
end

#print axioms ANTLocal.Ch20.SFD.PeelAdmissible.next
#print axioms ANTLocal.Ch20.SFD.replayInnerRun

@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.SFD

variable {F : Type*} [Field F] [DecidableEq F]

/-- Both exact quotients are taken with monic divisors. The first quotient
is the residue used by the physical GCD; the next pre-divided quotient is
prepared by the same instruction cycle that computes the emitted factor. -/
theorem PeelAdmissible.firstQuotient {t : InnerState F} (h : PeelAdmissible t) :
    (t.remainder/t.divisor).Monic ∧ t.divisor*(t.remainder/t.divisor)=t.remainder :=
  ⟨quotient_monic h.remainderMonic h.divisorMonic h.divisorDvd,
   divided_exactly _ _ h.divisorMonic.ne_zero h.divisorDvd⟩

theorem PeelAdmissible.step_data {t : InnerState F} (h : PeelAdmissible t) :
    let a := t.remainder/t.divisor
    let b := gcd a t.divisor
    let m := t.divisor/b
    innerStep t =
      ⟨⟨a,t.multiplicityScale,
        if m=1 then t.entries else t.entries++[(m,t.index*t.multiplicityScale)]⟩,
        b,t.index+1⟩ := by
  dsimp only
  unfold innerStep
  dsimp only
  rw [source_gcd_eq _ _ (.inl h.firstQuotient.1.ne_zero)]

/-- A terminal monic divisor of degree zero is the unit, and the physical
pre-divided numerator then equals the outer residual exactly. -/
theorem PeelAdmissible.terminal_division {t : InnerState F} (h : PeelAdmissible t)
    (done : t.divisor.natDegree=0) : t.divisor=1 ∧ t.remainder/t.divisor=t.remainder := by
  have one := eq_one_of_monic_natDegree_zero h.divisorMonic done
  simp [one]

end ANTLocal.Ch20.SFD
end

#print axioms ANTLocal.Ch20.SFD.PeelAdmissible.firstQuotient
#print axioms ANTLocal.Ch20.SFD.PeelAdmissible.step_data
#print axioms ANTLocal.Ch20.SFD.PeelAdmissible.terminal_division

@[expose] public section
open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch20.SFD

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Invariants exposed at precisely the two boundaries of a physical
nonunit phase. The characteristic branch can use the terminal derivative
fact even if earlier peels traversed intermediate zero derivatives. -/
theorem outerPhaseData (p w : ℕ) [CharP F p] (hp : p.Prime) (hw : 0<w)
    (hq : Fintype.card F=p^w) {f : F[X]} (t : State F) (valid : OuterCorrect f t)
    (active : t.remainder ≠ 1) :
    let g := t.remainder / monicGCD t.remainder t.remainder.derivative
    let init : InnerState F := ⟨t,g,1⟩
    let u := innerRun (t.remainder.natDegree+1) init
    PeelAdmissible init ∧ u.divisor=1 ∧ u.remainder.Monic ∧
      u.remainder.natDegree ≤ t.remainder.natDegree ∧
      u.remainder.derivative=0 ∧ u.multiplicityScale=t.multiplicityScale ∧
      p*(outerStep p w t).remainder.natDegree ≤ t.remainder.natDegree := by
  letI : Fact p.Prime := ⟨hp⟩
  let init : InnerState F := ⟨t,t.remainder/monicGCD t.remainder t.remainder.derivative,1⟩
  let u := innerRun (t.remainder.natDegree+1) init
  have law := inner_start p t valid active
  obtain ⟨unit,properties,bound,scale⟩ :=
    inner_correct (t.remainder.natDegree+1) init law (by change t.remainder.natDegree < _; omega)
  have dx0 : u.remainder.derivative=0 := by
    by_cases terminal : u.remainder=1
    · simp [terminal]
    have dh : 0<u.remainder.natDegree := Nat.pos_of_ne_zero
      (fun h ↦ terminal (eq_one_of_monic_natDegree_zero properties.monic h))
    have root := EdFComplexity.gcdDerivative_eq_self_eq_sfdPthRoot_pow
      p w hp hw hq u.remainder properties.monic dh
      (inner_terminal_gcd p u properties unit terminal)
    rw [← root,derivative_pow]
    simp [show (p:F)=0 from CharP.cast_eq_zero F p]
  exact ⟨⟨law.monic,law.divisorMonic,law.divides,law.divisorSquarefree⟩,unit,
    properties.monic,bound,dx0,scale,(outer_preserves p w hp hw hq t valid active).2.2⟩

end ANTLocal.Ch20.SFD
end

#print axioms ANTLocal.Ch20.SFD.outerPhaseData
