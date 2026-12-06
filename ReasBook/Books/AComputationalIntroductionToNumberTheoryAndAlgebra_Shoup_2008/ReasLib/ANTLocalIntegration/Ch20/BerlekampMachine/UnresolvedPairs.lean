/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Pass
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PairLaw

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial UniqueFactorizationMonoid ANTLocal.Ch20.Berlekamp.Probability
open scoped Classical BigOperators ENNReal

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The potential counts ordered distinct irreducible pairs in the same live block. -/
noncomputable def unresolvedPairs {ι : Type*} [Fintype ι] (p : ι → F[X]) (parts : List F[X]) :
    Finset (ι×ι) :=
  Finset.univ.filter fun i => i.1 ≠ i.2 ∧ ∃ b∈parts, p i.1∣b ∧ p i.2∣b

theorem mem_unresolvedPairs {ι : Type*} [Fintype ι] (p : ι → F[X])
    (parts : List F[X]) (i : ι×ι) :
    i∈unresolvedPairs p parts ↔ i.1 ≠ i.2 ∧ ∃ b∈parts, p i.1∣b ∧ p i.2∣b := by
  simp [unresolvedPairs]

theorem unresolvedPairs_bound {ι : Type*} [Fintype ι] (p : ι → F[X]) (parts : List F[X]) :
    (unresolvedPairs p parts).card ≤ (Fintype.card ι)^2 := by
  simpa [pow_two,Fintype.card_prod] using Finset.card_le_univ (unresolvedPairs p parts)

/-- Every slot written by the actual pass comes from an old slot, even though
complements are appended at the end of the physical factor agenda. -/
theorem passResult_mem_parent {v b : F[X]} {parts : List F[X]} (h : b∈passResult v [] parts []) :
    ∃ old∈parts, b=firstPiece v old ∨ b∈extraPiece v old := by
  have whereAt : b∈parts.map (firstPiece v) ∨ b∈(parts.map (extraPiece v)).flatten := by
    simpa [passResult,List.mem_append] using h
  rcases whereAt with selected|extra
  · obtain ⟨old,ho,eq⟩ := List.mem_map.mp selected
    exact ⟨old,ho,.inl eq.symm⟩
  · obtain ⟨list,hList,member⟩ := List.mem_flatten.mp extra
    obtain ⟨old,ho,eq⟩ := List.mem_map.mp hList
    exact ⟨old,ho,.inr (eq ▸ member)⟩

/-- A physical output piece divides its old block. Every irreducible dividing
the piece belongs to the same side of that block's GCD decision. -/
theorem pass_piece_side {v b child : F[X]} (monic : b.Monic) (sf : Squarefree b)
    (origin : child=firstPiece v b ∨ child∈extraPiece v b) :
    let d := trialLeft v b
    child∣b ∧ ((∀ p : F[X], Irreducible p → p∣child → p∣d) ∨
      (∀ p : F[X], Irreducible p → p∣child → ¬p∣d)) := by
  let d := trialLeft v b
  let q := b/d
  obtain ⟨ma,mb,prod,_⟩ := EDFMachine.split_outputs monic ((splitter F).comp v)
  change d.Monic at ma
  change q.Monic at mb
  change d*q=b at prod
  have leftD : d∣b := ⟨q,prod.symm⟩
  have rightD : q∣b := ⟨d,by rw [mul_comm,prod]⟩
  have sep : IsRelPrime d q := IsRelPrime.of_squarefree_mul (prod.symm ▸ sf)
  by_cases good : Proper v b
  · rcases origin with head|tail
    · have same : child=d := by simpa [firstPiece,good,d] using head
      rw [same]
      exact ⟨leftD,.inl (fun _ _ h => h)⟩
    · have same : child=q := by simpa [extraPiece,good,d,q] using tail
      rw [same]
      exact ⟨rightD,.inr (fun p hp h pd => hp.not_isUnit (sep pd h))⟩
  · have same : child=b := by rcases origin with head|tail <;> simp_all [firstPiece,extraPiece]
    subst child
    refine ⟨dvd_rfl,?_⟩
    by_cases hd : d=1
    · exact .inr (fun p hp _ pd => hp.not_isUnit (isUnit_of_dvd_one (hd ▸ pd)))
    · have positive : 0 < d.natDegree := ma.natDegree_pos.mpr hd
      have hq : q=1 := by
        by_contra h
        exact good ⟨positive,mb.natDegree_pos.mpr h⟩
      have same : d=b := by simpa [hq] using prod
      apply Or.inl
      intro p _ dp
      change p∣d
      rwa [same]

theorem unresolvedPairs_after_subset {ι : Type*} [Fintype ι]
    (p : ι → F[X]) {f v : F[X]} {parts : List F[X]}
    (agenda : BlockAgenda f parts) (sf : Squarefree f) :
    unresolvedPairs p (passResult v [] parts []) ⊆ unresolvedPairs p parts := by
  intro ij mem
  obtain ⟨ne,child,inPass,h₁,h₂⟩ := (mem_unresolvedPairs p _ ij).mp mem
  obtain ⟨b,hb,came⟩ := passResult_mem_parent inPass
  have bv : b∣f := agenda.dvd hb
  have d := (pass_piece_side (agenda.positive b hb).1 (sf.squarefree_of_dvd bv) came).1
  exact (mem_unresolvedPairs p _ ij).mpr ⟨ne,b,hb,h₁.trans d,h₂.trans d⟩

/-- When two primes survive in the same updated slot, both exact field tests
had the same outcome. The certificate uses the actual pass and exact GCD. -/
theorem unresolvedPairs_after_agree {ι : Type*} [Fintype ι] {r : ℕ}
    (p : ι → F[X]) {f : F[X]} {g : Fin r→F[X]} {parts : List F[X]}
    (agenda : BlockAgenda f parts) (sf : Squarefree f)
    (irred : ∀ i, Irreducible (p i)) (e : (Fin r→F) ≃ (ι→F))
    (coord : ∀ a i, AdjoinRoot.mk (p i) (samplePolynomial g a) =
      algebraMap F (AdjoinRoot (p i)) (e a i))
    (a : Fin r→F) (ij : ι×ι)
    (survives : ij∈unresolvedPairs p (passResult (samplePolynomial g a) [] parts [])) :
    Agree (splitterZero F) (e a ij.1) (e a ij.2) := by
  let v := samplePolynomial g a
  obtain ⟨_,child,inPass,h₁,h₂⟩ := (mem_unresolvedPairs p _ ij).mp survives
  obtain ⟨b,hb,original⟩ := passResult_mem_parent inPass
  let d := trialLeft v b
  have bm := (agenda.positive b hb).1
  obtain ⟨dvdB,side⟩ := pass_piece_side bm (sf.squarefree_of_dvd (agenda.dvd hb)) original
  obtain ⟨_,split⟩ := EqualDegreeOutput.monicGCD_spec ((splitter F).comp v) b bm
  have test {i : ι} (hd : p i∣b) : p i∣d ↔ e a i∈splitterZero F :=
    (split (p i)).trans ((and_iff_left hd).trans
      (divisor_of_splitter_iff (a:=v) (v:=((splitter F).comp v)) (e a i)
        (irred i) hd (coord a i) (by simp)))
  have c₁ := test (h₁.trans dvdB)
  have c₂ := test (h₂.trans dvdB)
  rcases side with yes|no
  · exact iff_of_true (c₁.mp (yes _ (irred _) h₁)) (c₂.mp (yes _ (irred _) h₂))
  · exact iff_of_false (fun h => no _ (irred _) h₁ (c₁.mpr h)) (fun h => no _ (irred _) h₂ (c₂.mpr h))

theorem unresolvedPairs_empty_of_complete {f : F[X]} {parts : List F[X]}
    (p : Fin (normalizedFactors f).card → F[X]) (monic : ∀ i, (p i).Monic)
    (irred : ∀ i, Irreducible (p i)) (injective : Function.Injective p)
    (agenda : BlockAgenda f parts) (count : parts.length=(normalizedFactors f).card) :
    unresolvedPairs p parts=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro ij h
  obtain ⟨ne,b,hb,first,last⟩ := (mem_unresolvedPairs p _ ij).mp h
  have one := agenda.irreducible_of_length count b hb
  have bm := (agenda.positive b hb).1
  exact ne (injective ((eq_of_monic_of_associated (monic ij.1) bm
    ((irred ij.1).associated_of_dvd one first)).trans
    (eq_of_monic_of_associated (monic ij.2) bm ((irred ij.2).associated_of_dvd one last)).symm))

theorem unresolvedPairs_card_zero_iff {r : ℕ} {f : F[X]} {g : Fin r→F[X]} {parts : List F[X]}
    (p : Fin (normalizedFactors f).card → F[X]) (monic : ∀ i, (p i).Monic)
    (irred : ∀ i, Irreducible (p i)) (injective : Function.Injective p)
    (cover : ∀ b, b.Monic → Irreducible b → b∣f → ∃ i, p i=b)
    (fm : f.Monic) (sf : Squarefree f) (basis : ValidBasis f g) (agenda : BlockAgenda f parts) :
    (unresolvedPairs p parts).card=0 ↔ parts.length=r := by
  have dim : r=(normalizedFactors f).card := basis_factor_count fm sf basis
  constructor
  · intro empty
    by_contra notEnough
    have bound := agenda.slotCount_normalized
    have less : parts.length < r := by omega
    obtain ⟨b,hb,reducible⟩ := agenda.reducible_slot fm sf basis less
    obtain ⟨bm,bpositive⟩ := agenda.positive b hb
    let one := BlockAgenda.initial bm bpositive
    have two : 2 ≤ (normalizedFactors b).card := by
      by_contra! tooSmall
      have tiny := one.slotCount_normalized
      have unique : [b].length=(normalizedFactors b).card := by
        simp only [List.length_cons,List.length_nil] at *
        omega
      exact reducible (one.irreducible_of_length unique b (by simp))
    have bd := agenda.dvd hb
    obtain ⟨q,product,good,unique,_,_⟩ := normalized_family b bm (sf.squarefree_of_dvd bd)
    let i : Fin (normalizedFactors b).card := ⟨0,by omega⟩
    let j : Fin (normalizedFactors b).card := ⟨1,by omega⟩
    have apart : i ≠ j := by intro same; have bad := congrArg Fin.val same; contradiction
    have qD (k : Fin (normalizedFactors b).card) : q k∣b :=
      product ▸ Finset.dvd_prod_of_mem q (Finset.mem_univ k)
    obtain ⟨u,hu⟩ := cover (q i) (good i).1 (good i).2 ((qD i).trans bd)
    obtain ⟨v,hv⟩ := cover (q j) (good j).1 (good j).2 ((qD j).trans bd)
    have diff : u ≠ v := fun eq => apart (unique (hu.symm.trans (eq ▸ hv)))
    have found : (u,v)∈unresolvedPairs p parts := (mem_unresolvedPairs p _ _).mpr
      ⟨diff,b,hb,hu.symm ▸ qD i,hv.symm ▸ qD j⟩
    rw [Finset.card_eq_zero.mp empty] at found
    exact Finset.notMem_empty _ found
  · intro h
    rw [unresolvedPairs_empty_of_complete p monic irred injective agenda (h.trans dim),Finset.card_empty]

end ANTLocal.Ch20.Berlekamp.B2Machine
end
