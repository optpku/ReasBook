/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.ClosedRadical
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.OddInput
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine SfdTransfer

def oddPrefix (body : FieldRAM.Program) (cont : ℕ) : Program :=
  Odd.oddInput ++ ([det (.jump 12)] ++ Odd.bankCode 12 cont (RandomFieldRAM.deterministicCode (closedRadical body)))

structure OddArchive {F : Type*} [Field F] [Fintype F] (f : F[X]) (bs : List (F[X]×ℕ))
    (z : State F) (resume C : ℕ) : Prop where
  pc : z.pc=resume
  live : z.status=.running
  card : z.naturals 15=Fintype.card F
  original : z.naturals 19=f.natDegree+1
  count : z.naturals 23=bs.length
  span : z.naturals 27=(blockData bs).length
  width : z.naturals 5=(squarefreeProduct bs).natDegree+1
  radical : ∀ i, i<(squarefreeProduct bs).natDegree+1 → z.fields (4*i+1)=(squarefreeProduct bs).coeff i
  header : ∀ i, i<2*bs.length → z.naturals (2*archiveNat (f.natDegree+1)+4*i+1)=(blockHeaders bs)[i]?.getD 0
  saved : ∀ i (hi : i<(blockData bs).length),
    z.fields (2*archiveField (f.natDegree+1)+4*i+1)=(blockData bs)[i]
  cleanField : ∀ i, f.natDegree+1 ≤ i → z.fields (2*i)=0
  cleanNat : ∀ i, 16 < 2*i → z.naturals (2*i)=0
  cost : z.fieldOps≤C*(f.natDegree^2+f.natDegree*Nat.size (Fintype.card F))+4*(f.natDegree+1)^2
  linearSpace : z.fieldSpace≤(8*C+262200)*(f.natDegree+1)

theorem OddArchive.space {F : Type*} [Field F] [Fintype F] {f : F[X]} {bs : List (F[X]×ℕ)}
    {z : State F} {r C : ℕ} (saved : OddArchive f bs z r C) :
    z.fieldSpace ≤ (8*C+262200)*(f.natDegree+1)^2 := by
  refine saved.linearSpace.trans (Nat.mul_le_mul_left _ ?_)
  rw [pow_two]
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- All computed SFD data and the radical occupy the odd bank. No virtual
SFD write can contaminate the unbounded even bank used by the stochastic stage. -/
theorem odd_prefix_run :
    ∃ (body : FieldRAM.Program) (C : ℕ), 0<C ∧
    ∀ {F : Type*} [Field F] [Fintype F] (P : Program) (resume : ℕ) (loc : Placed P 0 (oddPrefix body resume))
      (f : F[X]), f.Monic → 0<f.natDegree →
      ∃ n z bs, DetPath P (FieldRAM.initial (polynomialInput [Fintype.card F] [f])) z n ∧
        squarefreeDecomposition f bs ∧ OddArchive f bs z resume C := by
  obtain ⟨body,C,pos,main⟩ := closed_radical_run
  refine ⟨body,C,pos,?_⟩
  intro F _ _ P resume loc f hm hp
  let I := polynomialInput [Fintype.card F] [f]
  let w := f.natDegree+1
  obtain ⟨n,h,bs,sfd,kept,run⟩ := main f hm hp
  obtain ⟨pre,parts⟩ := placed_append loc
  obtain ⟨mid,bodyLoc⟩ := placed_append parts
  obtain ⟨k,v,kn,init,bank,free⟩ := Odd.input_run P f pre resume
  have br : P[11]?=some (det (.jump 12)) := mid 0 (by simp)
  have jump := B2Machine.jump_run P v br bank.pc bank.live
  let a := {v with pc:=12}
  have clean : Odd.Banked 12 resume (2*w) kn (fun i => (FieldRAM.initial I).fields (Odd.keepCell i))
      (FieldRAM.initial I) a := ⟨rfl,bank.live,bank.nat,bank.field,bank.keptNat,bank.keptField,bank.cost,bank.space⟩
  obtain ⟨j,z,p,corr⟩ := Odd.bank_run (RandomFieldRAM.deterministicCode (closedRadical body)) P I a bodyLoc
    clean n (by rw [run]; exact FieldRAM.Status.noConfusion)
  rw [run] at corr
  have nat (i : ℕ) (hi : i≠1) : z.naturals (2*i+1)=h.naturals i := by
    have rd := corr.nat i
    simpa only [Odd.workCell,Function.update_of_ne hi] using rd
  refine ⟨_,z,bs,init.trans (jump.trans p),sfd,corr.pc,corr.live,(nat 7 (by decide)).trans kept.card,
    (nat 9 (by decide)).trans kept.original,(nat 11 (by decide)).trans kept.count,
    (nat 13 (by decide)).trans kept.span,(nat 2 (by decide)).trans kept.width,?_,?_,?_,?_,?_,
    corr.cost.trans_le kept.cost,?_⟩
  · intro i hi
    have rd := corr.field (2*i)
    simpa only [Odd.workCell,←Nat.mul_assoc] using rd.trans (kept.radical i hi)
  · intro i hi
    have rd := nat (archiveNat (f.natDegree+1)+2*i) (by unfold archiveNat;omega)
    rw [show 2*archiveNat (f.natDegree+1)+4*i+1=2*(archiveNat (f.natDegree+1)+2*i)+1 by omega]
    exact rd.trans (kept.savedHeader i hi)
  · intro i hi
    have rd := corr.field (archiveField (f.natDegree+1)+2*i)
    rw [show 2*archiveField (f.natDegree+1)+4*i+1=Odd.workCell (archiveField (f.natDegree+1)+2*i) by unfold Odd.workCell;omega]
    exact rd.trans (kept.savedField i hi)
  · intro i hi
    rw [corr.keptField]
    change ((polynomialCoefficients f++[])[2*i]?).getD 0=0
    rw [List.append_nil,List.getElem?_eq_none (by simp only [polynomialCoefficients,List.length_ofFn];omega)]
    rfl
  · intro i high
    exact (corr.keptNat _ (by omega)).trans (free _ high)
  · have hr := kept.space
    change h.fieldSpace ≤ (4*C+131100)*w at hr
    apply corr.space.trans
    apply max_le
    · have one : 1 ≤ w := Nat.le_add_left 1 _
      have sq : w ≤ w^2 := by nlinarith only [Nat.mul_le_mul_left w one]
      change 2*w ≤ (8*C+262200)*w
      nlinarith only [Nat.zero_le (C*w),Nat.zero_le w]
    · change 2*h.fieldSpace ≤ (8*C+262200)*w
      nlinarith only [hr]
end ANTLocal.Ch20.Berlekamp.Handoff
end
