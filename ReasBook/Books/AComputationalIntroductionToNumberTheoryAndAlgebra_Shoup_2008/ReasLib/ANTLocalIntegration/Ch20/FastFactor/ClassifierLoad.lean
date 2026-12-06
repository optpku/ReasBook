/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentSplit
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.ZeroBank
import Mathlib.Tactic

/-! Move a reduced trace or norm from the composition accumulator to the
existing EDF classifier, zero its scratch banks, and save the agenda degree. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation EDFMachine Berlekamp Berlekamp.Machine Berlekamp.B2Machine

abbrev savedBandDegree := 769

def classifierPorts : List NatCommand := splitPorts ++
  [.copy 131 binaryWidthReg,.copy savedBandDegree 201,.constant 201 1,
   .copy zeroPtr 18,.sub zeroLen 18 ctlOne]

def classifierLoadCode (e : ℕ) : Program :=
  bankCopyCode e 18 21 ++ (controlCode classifierPorts ++
    ([det (.fieldConst 17 1)] ++ zeroCode (e+22)))

set_option maxRecDepth 8192 in
theorem classifier_load {F : Type*} [Field F] (P : Program) (e k q w : ℕ)
    (g r : F[X]) (gm : g.Monic) (s : State F) (loc : Placed P e (classifierLoadCode e))
    (st : SegmentResult s e g r) (degree : s.naturals 201=k) (card : s.naturals 202=q)
    (bits : s.naturals binaryWidthReg=w) :
    let d := g.natDegree
    ∃ fuel z, DetPath P s z fuel ∧ z.pc=e+27 ∧ z.status=.running ∧
      TracePorts z d ∧ TraceMemory z d g r 0 ∧ z.naturals 131=w ∧ z.naturals 201=1 ∧
      z.naturals 202=q ∧ z.naturals savedBandDegree=k ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace≤max s.fieldSpace (6*d+1) ∧ (∀ i, 6*d+1≤ i → z.fields i=s.fields i) ∧
      ∀ i, 132≤ i → i∉[201,moveSrc,moveDst,moveCount,zeroPtr,zeroLen,savedBandDegree] → z.naturals i=s.naturals i := by
  let d := g.natDegree
  obtain ⟨copy,rest⟩ := placed_append (xs:=bankCopyCode e 18 21) loc
  obtain ⟨prep,rest⟩ := placed_append (xs:=controlCode classifierPorts) rest
  obtain ⟨single,zero⟩ := placed_append (xs:=[det (.fieldConst 17 1)]) rest
  obtain ⟨a,path,pc,live,fr,sample,mem,fee,room⟩ :=
    bank_copy P e 18 21 (3*d+1) (d+1) d s copy st.pc st.live st.ctrl.accumulator st.ctrl.generator
      (by decide) st.ctrl.width st.zero st.one (.inr (by omega))
  let b := controlState classifierPorts a
  let c := FieldRAM.nextField b d (1:F) [] 0
  have t₁ : DetPath P a b 12 := control_run P (e+9) _ a prep pc live
  have keep (i : ℕ) (h : i≠moveSrc ∧ i≠moveDst ∧ i≠moveCount) := fr i h.1 h.2.1 h.2.2
  have aw : a.naturals 17=d := (keep 17 (by decide)).trans st.ctrl.width
  have aa : a.naturals 18=3*d+1 := (keep 18 (by decide)).trans st.ctrl.accumulator
  have ab : a.naturals 21=d+1 := (keep 21 (by decide)).trans st.ctrl.generator
  have ap : a.naturals 93=6*d+1 := (keep 93 (by decide)).trans st.ctrl.product
  have az := (keep ctlZero (by decide)).trans st.zero
  have ao := (keep ctlOne (by decide)).trans st.one
  have ak := (keep 201 (by decide)).trans degree
  have aq := (keep 202 (by decide)).trans card
  have ax := (keep binaryWidthReg (by decide)).trans bits
  have bpc : b.pc=e+21 := by simp [b,classifierPorts,splitPorts,controlState,NatCommand.apply,pc,Nat.add_assoc]
  have b17 : b.naturals 17=d := aw
  have f1 : P[e+21]?=some (det (.fieldConst 17 1)) := single 0 (by decide)
  have t₂ : DetPath P b c 1 := by
    apply DetPath.one (by simpa only [bpc] using f1)
    simp [FieldRAM.step,bpc,show b.status=.running from live,det_fetch f1,b17,c]
  have ready : ZeroAt c (e+22) (3*d+1) (3*d) := by
    constructor <;> simp [c,FieldRAM.nextField,FieldRAM.touch,b,classifierPorts,splitPorts,controlState,
      NatCommand.apply,NatCommand.effect,NatCommand.copy,pc,live,Nat.add_assoc,aw,aa,az,ao] <;> omega
  obtain ⟨z,t₃,done,regs,noFee,space,cleared,frame⟩ := zero_run P (e+22) (3*d+1) (3*d) c zero ready
  have post (i : ℕ) (h : i≠zeroPtr ∧ i≠zeroLen) : z.naturals i=b.naturals i := regs i h.1 h.2
  have ports : TracePorts z d := by
    constructor <;> rw [post _ (by decide)] <;>
      simp [b,classifierPorts,splitPorts,controlState,NatCommand.apply,NatCommand.effect,NatCommand.copy,
        az,ao,aw,aa,ab,ap] <;> omega
  have cm (i : ℕ) (hi : i≠d) : c.fields i=a.fields i := Function.update_of_ne hi _ _
  have result : TraceMemory z d g r 0 := by
    constructor
    · intro i hi
      rw [frame i (.inl (by omega))]
      by_cases eq : i=d
      · subst i;change Function.update b.fields d (1:F) d=_
        rw [Function.update_self,show d=g.natDegree from rfl,coeff_natDegree,gm]
      · exact (cm i eq).trans ((mem i (.inl (by omega))).trans (st.modulus i (by omega)))
    · intro i hi
      exact (frame _ (.inl (by omega))).trans ((cm _ (by omega)).trans ((sample i hi).trans (st.acc i hi)))
    · intro i hi
      simpa using cleared i (by omega)
    · intro i hi
      rw [show 4*d+1+i=3*d+1+(d+i) by omega];exact cleared _ (by omega)
  refine ⟨_,z,path.trans (t₁.trans (t₂.trans t₃)),done.pc.trans (by omega),done.live,ports,result,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (rw [post _ (by decide)];simpa [b,classifierPorts,splitPorts,controlState,NatCommand.apply,
    NatCommand.effect,NatCommand.copy,az,ao,ax,aq,ak])
  · exact noFee.trans fee
  · have bound : c.fieldSpace ≤ max s.fieldSpace (6*d+1) := by
      change max b.fieldSpace (d+1) ≤ _
      exact max_le (room.trans (max_le_max_left _ (max_le (by omega) (by omega)))) (le_max_of_le_right (by omega))
    exact space.trans (max_le bound (le_max_of_le_right (by omega)))
  · intro i hi
    exact (frame i (.inr (by omega))).trans ((cm _ (by omega)).trans (mem i (.inr (by omega))))
  · intro i lo exclude
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at exclude
    rw [post _ (by tauto)]
    simp [b,classifierPorts,splitPorts,controlState,NatCommand.apply,NatCommand.effect,NatCommand.copy,
      Function.update_of_ne (by omega : i≠120),Function.update_of_ne (by omega : i≠121),
      Function.update_of_ne (by omega : i≠122),Function.update_of_ne (by omega : i≠123),
      Function.update_of_ne (by omega : i≠124),Function.update_of_ne (by omega : i≠129),
      Function.update_of_ne (by omega : i≠130),Function.update_of_ne (by omega : i≠131),
      Function.update_of_ne (by tauto : i≠201),Function.update_of_ne (by tauto : i≠savedBandDegree),
      Function.update_of_ne (by tauto : i≠zeroPtr),Function.update_of_ne (by tauto : i≠zeroLen)]
    exact keep _ (by tauto)

end ANTLocal.Ch20.FastFactor
end
