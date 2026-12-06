/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.ComposeBanks
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.Berlekamp ANTLocal.Ch20.Berlekamp.B1Machine ANTLocal.Ch20.Berlekamp.B2Machine

def loadPortsFrom (high : Bool) : List NatCommand :=
  [.constant ctlZero 0, .constant ctlOne 1, .constant 738 2, .add hornerTable (if high then 741 else 20) 738,
   .copy powerSlot hornerTable, .copy powerLeft 85, .copy hornerWidth 85, .copy hornerLeft 85,
   .mul hornerCoeffs 85 17, .add hornerCoeffs hornerTable hornerCoeffs,
   .add 739 700 ctlOne, .mul 740 85 85, .mul 739 739 740,
   .add hornerTemp hornerCoeffs 739, .add 93 19 17]

def frobeniusLoadFrom (high : Bool) (e : ℕ) : Program :=
  controlCode (loadPortsFrom high) ++ (bankCopyCode (e+15) 21 hornerCoeffs ++
    (bankCopyCode (e+24) 18 21 ++ bankCopyCode (e+33) 22 18))

/-- Save the reduced X seed before overwriting its bank with X^q, then transfer the unit
to the accumulator. The three copies preserve both zero scratch banks and all future slots. -/
theorem frobenius_load_from {F : Type*} [Field F] (P : Program) (high : Bool) (e m h q origin : ℕ)
    (f base xq : F[X]) (s : State F) (loc : Placed P e (frobeniusLoadFrom high e))
    (pc : s.pc=e) (live : s.status=.running) (count : s.naturals 700=m) (block : s.naturals 85=h)
    (reg : PowerRegs s f.natDegree q 0) (banks : PowerBanks s f.natDegree f base xq)
    (low : base.natDegree<f.natDegree) (fits : f.natDegree ≤ h*h)
    (port : s.naturals (if high then 741 else 20)=origin) (originBound : 9*f.natDegree+3 ≤ origin+2)
    (external : ∀ j, 9*f.natDegree+3 ≤ j → s.fields j=0) :
    let d := f.natDegree
    let src := origin+2
    let p := src+h*d
    let temp := p+(m+1)*(h*h)
    ∃ ticks z, DetPath P s z ticks ∧ BabyAt z (e+42) src h f xq 1 ∧
      ComposeArgs z src p temp h h ∧ (∀ j < h*h, z.fields (p+j)=base.coeff j) ∧
      (∀ j, p+h*h ≤ j → z.fields j=0) ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace (p+d) := by
  let d := f.natDegree
  let src := origin+2
  let p := src+h*d
  let temp := p+(m+1)*(h*h)
  obtain ⟨ports,rest⟩ := placed_append loc
  obtain ⟨first,rest⟩ := placed_append rest
  obtain ⟨second,third⟩ := placed_append rest
  let a := controlState (loadPortsFrom high) s
  have prep : DetPath P s a 15 := control_run P e (loadPortsFrom high) s ports pc live
  have layout :
      a.pc=e+15 ∧ a.naturals ctlZero=0 ∧ a.naturals ctlOne=1 ∧
      a.naturals 17=d ∧ a.naturals 18=3*d+1 ∧ a.naturals 19=5*d+1 ∧
      a.naturals 20=9*d+1 ∧ a.naturals 21=d+1 ∧ a.naturals 22=2*d+1 ∧
      a.naturals 93=6*d+1 ∧ a.naturals powerSlot=src ∧ a.naturals powerLeft=h ∧
      a.naturals hornerTable=src ∧ a.naturals hornerCoeffs=p ∧ a.naturals hornerTemp=temp ∧
      a.naturals hornerWidth=h ∧ a.naturals hornerLeft=h := by
    cases high <;> simp only [Bool.false_eq_true,if_false,if_true] at port <;> simp [a,loadPortsFrom,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,pc,
      reg.width,reg.acc,reg.work,reg.scratch,reg.base,reg.one,block,count,d,src,p,temp,port,Nat.add_assoc]
    <;> first | omega | (rw [←port,reg.scratch];omega)
  obtain ⟨pcA,zeroA,oneA,dA,accA,workA,scratchA,baseA,unitA,prodA,slotA,numA,tabA,ptA,tmpA,hwA,hlA⟩ := layout
  have large : 9*d+3 ≤ p := originBound.trans (Nat.le_add_right _ _)
  obtain ⟨u, save, pcU,liveU, nu, seed,fu,feeU,spaceU⟩ :=
    bank_copy P (e+15) 21 hornerCoeffs (d+1) p d a first pcA live baseA ptA (by decide)
      dA zeroA oneA (.inl (by omega))
  have uR (i) (safe : i≠moveSrc ∧ i≠moveDst ∧ i≠moveCount) :
      u.naturals i=a.naturals i := nu i safe.1 safe.2.1 safe.2.2
  obtain ⟨v, transfer,pcV,liveV,nv,gen,fv,feeV,spaceV⟩ :=
    bank_copy P (e+24) 18 21 (3*d+1) (d+1) d u second (pcU.trans (by omega)) liveU
      ((uR _ (by decide)).trans accA) ((uR _ (by decide)).trans baseA) (by decide)
      ((uR _ (by decide)).trans dA) ((uR _ (by decide)).trans zeroA)
      ((uR _ (by decide)).trans oneA) (.inr (by omega))
  have vR (i) (safe : i≠moveSrc ∧ i≠moveDst ∧ i≠moveCount) :
      v.naturals i=a.naturals i := (nv i safe.1 safe.2.1 safe.2.2).trans (uR i safe)
  obtain ⟨z, init,pcZ,liveZ,nz,unit,fz,feeZ,spaceZ⟩ :=
    bank_copy P (e+33) 22 18 (2*d+1) (3*d+1) d v third (pcV.trans (by omega)) liveV
      ((vR _ (by decide)).trans unitA) ((vR _ (by decide)).trans accA) (by decide)
      ((vR _ (by decide)).trans dA) ((vR _ (by decide)).trans zeroA)
      ((vR _ (by decide)).trans oneA) (.inl (by omega))
  have zR (i) (safe : i≠moveSrc ∧ i≠moveDst ∧ i≠moveCount) :
      z.naturals i=a.naturals i := (nz i safe.1 safe.2.1 safe.2.2).trans (vR i safe)
  have old (j) (mod1 : j<p ∨ p+d≤j) (mod2 : j<d+1 ∨ d+1+d≤j) (mod3 : j<3*d+1 ∨ 3*d+1+d≤j) :
      z.fields j=s.fields j := (fz j mod3).trans ((fv j mod2).trans (fu j mod1))
  dsimp only
  refine ⟨_,z,prep.trans (save.trans (transfer.trans init)),?_,?_,?_,?_,feeZ.trans (feeV.trans feeU),?_⟩
  · refine ⟨pcZ.trans (by omega),liveZ,?_,(zR _ (by decide)).trans slotA,(zR _ (by decide)).trans numA,
      (zR _ (by decide)).trans zeroA,(zR _ (by decide)).trans oneA,?_,?_,?_,?_⟩
    · exact ⟨(zR _ (by decide)).trans dA,(zR _ (by decide)).trans accA,
        (zR _ (by decide)).trans workA,(zR _ (by decide)).trans scratchA,
        (zR _ (by decide)).trans baseA,(zR _ (by decide)).trans prodA⟩
    · intro j hj; change j<d at hj
      exact (unit j hj).trans ((fv _ (.inr (by omega))).trans ((fu _ (.inl (by omega))).trans (banks.unit j hj)))
    · intro j hj; change j<d at hj
      exact (fz _ (.inl (by omega))).trans ((gen j hj).trans ((fu _ (.inl (by omega))).trans (banks.acc j hj)))
    · intro j hj; change j<d at hj
      exact (old j (.inl (by omega)) (.inl (by omega)) (.inl (by omega))).trans (banks.modulus j (by omega))
    · intro j hj; change j<2*d at hj
      have eq := old (6*d+1+j) (.inl (by omega)) (.inr (by omega)) (.inr (by omega))
      apply eq.trans
      by_cases hj' : j<d
      · rw [show 6*d+1+j = 5*d+1+(d+j) by omega]; exact banks.workZero (d+j) (by omega)
      · rw [show 6*d+1+j = 7*d+1+(j-d) by omega]; exact banks.outZero (j-d) (by omega)
  · exact ⟨(zR _ (by decide)).trans tabA,(zR _ (by decide)).trans ptA,
      (zR _ (by decide)).trans tmpA,(zR _ (by decide)).trans hwA,(zR _ (by decide)).trans hlA⟩
  · intro j hj
    by_cases short : j<d
    · exact (fz _ (.inr (by omega))).trans ((fv _ (.inr (by omega))).trans
        ((seed j short).trans (banks.base j short)))
    · change z.fields (p+j)=base.coeff j
      rw [old _ (.inr (by omega)) (.inr (by omega)) (.inr (by omega)),external _ (by change 9*d+3≤_; omega)]
      exact (coeff_eq_zero_of_natDegree_lt (low.trans_le (by omega))).symm
  · intro j hj; change p+h*h≤j at hj; change d≤h*h at fits
    exact (old _ (.inr (by omega)) (.inr (by omega)) (.inr (by omega))).trans (external _ (by change 9*d+3≤_; omega))
  · change z.fieldSpace≤max s.fieldSpace (p+d)
    change u.fieldSpace≤max s.fieldSpace _ at spaceU
    exact spaceZ.trans (by omega)

/-- The table-output routine uses the low workspace immediately after the power banks. -/
abbrev loadPorts := loadPortsFrom false
abbrev frobeniusLoadCode := frobeniusLoadFrom false

theorem frobenius_load_run {F : Type*} [Field F] (P : Program) (e m h q : ℕ)
    (f base xq : F[X]) (s : State F) (loc : Placed P e (frobeniusLoadCode e))
    (pc : s.pc=e) (live : s.status=.running) (count : s.naturals 700=m) (block : s.naturals 85=h)
    (reg : PowerRegs s f.natDegree q 0) (banks : PowerBanks s f.natDegree f base xq)
    (low : base.natDegree<f.natDegree) (fits : f.natDegree ≤ h*h)
    (external : ∀ j, 9*f.natDegree+3 ≤ j → s.fields j=0) :
    let d := f.natDegree
    let src := 9*d+3
    let p := src+h*d
    let temp := p+(m+1)*(h*h)
    ∃ ticks z, DetPath P s z ticks ∧ BabyAt z (e+42) src h f xq 1 ∧
      ComposeArgs z src p temp h h ∧ (∀ j < h*h, z.fields (p+j)=base.coeff j) ∧
      (∀ j, p+h*h ≤ j → z.fields j=0) ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace (p+d) := by
  simpa only [Nat.add_assoc, Nat.reduceAdd] using
    frobenius_load_from P false e m h q (9*f.natDegree+1) f base xq s loc pc live count block reg banks low fits
      reg.scratch (by omega) external

end ANTLocal.Ch20.FastFactor
end
