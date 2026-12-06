/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.TagSource
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.TagFinish
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Tag
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine SfdTransfer Handoff

def postCode (e : ℕ) : Program := setupCode e ++ (allCode (e+40) (e+241) ++ TagFinish.code (e+241))

private theorem all_size (e r : ℕ) : (allCode e r).length=201 := by
  simp only [allCode,scan,MultiplicityTest.code,List.length_append,List.length_singleton,bankCode_length]
  rfl

def postCharge (D : ℕ) := D*(2*(D+1)+1)*D
def postCap (C D : ℕ) := (8*C+400000)*(D+1)^2

/-- Actual deterministic terminal program for the banked square-free result.
Every required width, multiplicity and coefficient is returned at its exact
public address, with a cubic charge and a fixed quadratic workspace. -/
theorem complete_output_cap {F : Type*} [Field F] [Fintype F] (P : Program) (e cap : ℕ)
    (f : F[X]) (bs : List (F[X]×ℕ)) (xs : List F[X]) (s : State F) (loc : Placed P e (postCode e))
    (pc : s.pc=e) (live : s.status=.running) (finite : FiniteMemory s) (fit : s.fieldSpace ≤ 2*cap)
    (largeCap : 400000*(f.natDegree+1) ≤ cap) (positive : 0 < f.natDegree) (sfd : squarefreeDecomposition f bs) (prod : xs.prod=squarefreeProduct bs)
    (good : ∀ p∈xs,p.Monic ∧ Irreducible p) (nd : xs.Nodup) (source : Source (f.natDegree+1) bs xs s) :
    ∃ n z, DetPath P s z n ∧ z.status=.done ∧ FullFactorization f (FieldRAM.readOutput z) ∧
      z.fieldOps ≤ s.fieldOps+postCharge f.natDegree ∧ z.fieldSpace ≤ 2*cap := by
  let D := f.natDegree
  let w := D+1
  let R := squarefreeProduct bs
  let words := blockHeaders (attachMultiplicities bs xs)
  let data := (xs.map polynomialCoefficients).flatten
  obtain ⟨pre,rest⟩ := placed_append loc
  obtain ⟨body,fin⟩ := placed_append rest
  have runLoc : Placed P (e+40) (allCode (e+40) (e+241)) := body
  have finishLoc : Placed P (e+241) (TagFinish.code (e+241)) := by
    change Placed P (e+40+(allCode (e+40) (e+241)).length) _ at fin
    rw [all_size] at fin;exact fin
  obtain ⟨rm,_,rp,rd,_⟩ := radical_spec bs sfd positive
  obtain ⟨xm,deg,len,width⟩ := prime_dimensions xs good
  have degR : RadicalProduct.degSum xs=R.natDegree := deg.symm.trans (congrArg natDegree prod)
  have total : data.length=RadicalProduct.widthSum xs := width_eq xs
  have nr : xs.length ≤ D := len.trans (degR ▸ rd)
  have nb : bs.length ≤ D := (block_dimensions bs sfd positive).1
  have nc : (blockData bs).length ≤ 2*D :=
    (block_dimensions bs sfd positive).2.1.trans_le (block_dimensions bs sfd positive).2.2.1
  have dim : RadicalProduct.degSum xs ≤ D := degR ▸ rd
  have span : data.length ≤ 2*D := by omega
  have nz : 0 < xs.length := by
    by_contra h
    have nil := List.length_eq_zero_iff.mp (show xs.length=0 by omega)
    rw [nil,List.prod_nil] at prod
    rw [←prod,Polynomial.natDegree_one] at rp
    omega
  have blockWidth (b) (hb : b∈bs) : b.1.natDegree+1 ≤ w := by
    have hdiv : b.1∣R := List.dvd_prod (List.mem_map.mpr ⟨b,hb,rfl⟩)
    exact Nat.add_le_add_right ((natDegree_le_of_dvd hdiv rm.ne_zero).trans rd) 1
  have each (p) (hp : p∈xs) : p.Monic ∧ p.natDegree ≤ w := by
    refine ⟨(good p hp).1,?_⟩
    have d := natDegree_le_of_dvd (List.dvd_prod hp) xm.ne_zero
    rw [deg] at d;dsimp [w];omega
  have one : 1≤w := Nat.le_add_left 1 _
  have dimD : D < w := Nat.lt_succ_self _
  change 400000*w ≤ cap at largeCap
  have cellBound : heldA w+4*(blockData bs).length+4*w+1 ≤ 2*cap := by
    unfold heldA archiveField;omega
  have fitSmall : scratchAt w+w+3 ≤ cap := by unfold scratchAt;omega
  obtain ⟨j,t,initialized,ports,rows,cells,savedLen,savedSpan,savedT,srcField,op0,sp0⟩ := setup_run P e w bs xs
    s pre pc live source (by dsimp [w];omega) (by dsimp [w];omega)
  have separ : heldH w+8*bs.length ≤ tableAt w := by unfold heldH archiveNat tableAt;dsimp [w];omega
  have low : 0+RadicalProduct.widthSum xs ≤ scratchAt w := by unfold scratchAt;dsimp [w];omega
  obtain ⟨k,u,tagged,pcU,run,table,_,saved,_,inputs,fee,space⟩ := all_run P (e+40) (e+241) cap w
    (heldA w) (heldH w) (scratchAt w) bs runLoc blockWidth (by unfold heldA;omega) (by unfold heldH archiveNat;omega)
    cellBound fitSmall xs 0 (tableAt w) t ports (finite_after_path initialized finite) (sp0.trans_le fit) separ low cells rows each
  have nw : words.length=2*xs.length := by simp [words,length_headers,attachMultiplicities]
  have val (i) (h : i < words.length) : 0 < (words[i]?.getD 0) := by
    apply positive_words (attachMultiplicities bs xs) _ i h
    intro b hb
    obtain ⟨p,bp,rfl⟩ := List.mem_map.mp hb
    exact tag_positive p (good p bp).2 bs (fun a ha => (sfd.1 a ha).2.2.2) (prod ▸ List.dvd_prod bp)
  have getData i (hi : i < data.length) : u.fields (2*i)=data[i] :=
    (inputs i (by unfold scratchAt;dsimp [w];omega)).trans ((congrFun srcField _).trans (source.data _ hi))
  obtain ⟨l,z,final,halt,outN,outF,charge,foot⟩ := TagFinish.finish P (e+241) (tableAt w) u words data
    finishLoc pcU run ((saved 71 (by decide)).trans (savedLen.trans nw.symm)) ((saved 73 (by decide)).trans savedSpan)
    ((saved 83 (by decide)).trans savedT) (by unfold tableAt;dsimp [w];omega) (by unfold tableAt;omega) (by omega)
    (fun i hi => tagged_headers _ _ _ _ table i (by omega)) val getData
  have charged : z.fieldOps ≤ s.fieldOps+postCharge D := by
    have bound := Nat.mul_le_mul (Nat.mul_le_mul_right (2*w+1) nb) dim
    dsimp only [postCharge];change _ ≤ s.fieldOps+D*(2*w+1)*D
    omega
  refine ⟨_,z,initialized.trans (tagged.trans final),halt,restore_complete bs sfd positive xs prod good nd _ ⟨outN,?_⟩,
    charged,foot.trans (max_le space ?_)⟩
  · simpa only [data,attachMultiplicities,List.map_map,Function.comp_def] using outF
  · change 2*data.length+1 ≤ 2*cap
    unfold scratchAt at fitSmall;dsimp [w] at fitSmall;omega
theorem complete_output {F : Type*} [Field F] [Fintype F] (P : Program) (e C : ℕ)
    (f : F[X]) (bs : List (F[X]×ℕ)) (xs : List F[X]) (s : State F) (loc : Placed P e (postCode e))
    (pc : s.pc=e) (live : s.status=.running) (finite : FiniteMemory s) (fit : s.fieldSpace ≤ 2*postCap C f.natDegree)
    (positive : 0 < f.natDegree) (sfd : squarefreeDecomposition f bs) (prod : xs.prod=squarefreeProduct bs)
    (good : ∀ p∈xs,p.Monic ∧ Irreducible p) (nd : xs.Nodup) (source : Source (f.natDegree+1) bs xs s) :
    ∃ n z, DetPath P s z n ∧ z.status=.done ∧ FullFactorization f (FieldRAM.readOutput z) ∧
      z.fieldOps ≤ s.fieldOps+postCharge f.natDegree ∧ z.fieldSpace ≤ 2*postCap C f.natDegree := by
  apply complete_output_cap P e (postCap C f.natDegree) f bs xs s loc pc live finite fit _ positive sfd prod good nd source
  unfold postCap
  have a : 400000*(f.natDegree+1) ≤ (8*C+400000)*(f.natDegree+1) :=
    Nat.mul_le_mul_right _ (by omega)
  exact a.trans (Nat.mul_le_mul_left _ (by rw [pow_two];exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

end ANTLocal.Ch20.Berlekamp.Tag
end
