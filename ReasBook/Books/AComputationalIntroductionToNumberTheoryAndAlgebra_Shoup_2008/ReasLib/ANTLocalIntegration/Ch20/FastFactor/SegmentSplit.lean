/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentJoin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Merged
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp
open ANTLocal.Ch20.Berlekamp.Machine ANTLocal.Ch20.Berlekamp.B2Machine

def splitPorts : List NatCommand :=
  [.copy 120 17, .copy 121 21, .add 122 18 17, .copy 123 18,
   .copy 124 ctlOne, .copy 129 93, .copy 130 ctlZero]

def segmentSplitCode (e ret : ℕ) : Program :=
  controlCode splitPorts ++ ([det (.fieldConst 17 1)] ++
    (deterministic (traceGcdCode (e+8)) ++ deterministic (traceDivideCode (e+101) ret)))

set_option maxRecDepth 8192 in
/-- Extract the two actual monic factors selected by the value in the segment
accumulator. This includes the GCD normalization and the exact polynomial division. -/
theorem segment_split_run {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : Program) (I : FieldRAM.Input F) (t e ret : ℕ) (f v : F[X])
    (hm : f.Monic) (hd : 0 < f.natDegree) (small : v.natDegree < f.natDegree)
    (loc : Placed P e (segmentSplitCode e ret)) (s : State F)
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t = s)
    (st : SegmentResult s e f v) :
    let d := f.natDegree
    let h := monicGCD v f
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             z.pc = ret ∧ z.status = .running ∧ h.Monic ∧ (f/h).Monic ∧ h*(f/h)=f ∧
             z.naturals 8=h.natDegree ∧ (f/h).natDegree=d-h.natDegree ∧
             (∀ j < d+1, z.fields j=h.coeff j) ∧
             (∀ j < d+1-h.natDegree, z.fields (10*d+2+(h.natDegree+j))=(f/h).coeff j) ∧
             (∀ i, 11*d+4 ≤ i → z.fields i=s.fields i) ∧
             z.fieldOps ≤ s.fieldOps + IPTCost.denseGcdCount (d+1) +
               (h.natDegree+1)+2*h.natDegree*(d+1-h.natDegree) ∧
             z.fieldSpace ≤ max s.fieldSpace (11*d+4) := by
  let d := f.natDegree
  let raw := RandomFieldRAM.deterministicCode P
  let u := controlState splitPorts s
  let a := FieldRAM.nextField u d (1:F) [] 0
  obtain ⟨ports,rest⟩ := placed_append loc
  obtain ⟨unit,rest⟩ := placed_append rest
  obtain ⟨gcd,div⟩ := placed_append rest
  have prep : DetPath P s u 7 := control_run P e _ s ports st.pc st.live
  have pcU : u.pc = e+7 := by
    simp [u,splitPorts,controlState,NatCommand.apply,st.pc,Nat.add_assoc]
  have dU : u.naturals 17 = d := by
    simp [u,splitPorts,controlState,NatCommand.apply,NatCommand.effect,NatCommand.copy,st.ctrl.width,d]
  have pt : TracePorts a d := by
    constructor <;> simp [a,u,splitPorts,NatCommand.copy,controlState,NatCommand.apply,NatCommand.effect,
      FieldRAM.nextField,FieldRAM.touch,st.ctrl.width,st.ctrl.accumulator,st.ctrl.generator,
      st.ctrl.product,st.zero,st.one,d] <;> omega
  have f7 : P[e+7]? = some (det (.fieldConst 17 1)) := unit 0 (by simp)
  have op : DetPath P u a 1 := by
    apply DetPath.one (by simpa only [pcU] using f7)
    simp [FieldRAM.step,pcU,show u.status=.running from st.live,det_fetch f7,dU,a]
  have atA := RadicalProduct.advance_path I (prep.trans op) (t:=t) entry
  change FieldRAM.run raw I (t+8)=a at atA
  have pcA : a.pc=e+8 := by change u.pc+1=_; omega
  have fA (j) (hj : j<d+1) : a.fields j=f.coeff j := by
    by_cases eq : j=d
    · subst j
      change Function.update u.fields d (1:F) d = f.coeff f.natDegree
      rw [Function.update_self,coeff_natDegree,hm]
    · exact (Function.update_of_ne eq _ _).trans (st.modulus j (by omega))
  have vA (j) (hj : j<d) : a.fields (3*d+1+j)=v.coeff j :=
    (Function.update_of_ne (by omega : 3*d+1+j≠d) _ _).trans (st.acc j hj)
  have getG (j) (hj : j<93) : raw[(e+8)+j]?=(traceGcdCode (e+8))[j]? := by
    have b : j < (traceGcdCode (e+8)).length := by rwa [traceGcdCode_length]
    rw [List.getElem?_eq_getElem b]; exact det_fetch (placed_det gcd (List.getElem?_eq_getElem b))
  have getD (j) (hj : j<40) : raw[(e+101)+j]?=(traceDivideCode (e+101) ret)[j]? := by
    have b : j < (traceDivideCode (e+101) ret).length := by rwa [traceDivideCode_length]
    rw [List.getElem?_eq_getElem b]; exact det_fetch (placed_det div (List.getElem?_eq_getElem b))
  obtain ⟨k,r⟩ := traceGcd_correct raw I (t+8) (e+8) d f v getG (atA ▸ pcA)
    (atA ▸ st.live) (atA ▸ pt) (atA ▸ fA) (atA ▸ vA) hm rfl hd small
  let b := FieldRAM.run raw I (t+8+k)
  have ptB : TracePorts b d := (atA ▸ pt).congr (fun i hi => r.nats i (by
    simp at hi; omega))
  have divR := traceDivide_correct raw I (t+8+k) (e+101) ret d f v getD (r.pc.trans (by omega))
    r.live ptB r.gcdWidth r.gcdCoefficients r.gcdFits r.saved hm rfl
  dsimp only at divR ⊢
  let h := monicGCD v f
  let fuel := ANTLocal.Ch20.DistinctDegree.normalizePackedFuel (h.natDegree+1)+13+
    ANTLocal.Ch20.DistinctDegree.Quotient.quotientFuel h.natDegree (d+1)
  refine ⟨8+k+fuel,?_⟩; rw [show t+(8+k+fuel)=t+8+k+fuel by omega]
  refine ⟨divR.pc,divR.live,divR.leftMono,divR.rightMono,divR.product,divR.leftDegree,divR.rightDegree,
    divR.leftCoefficients,divR.rightCoefficients,?_,?_,?_⟩
  · intro i hi
    exact (divR.frame i hi).trans ((r.frame i (by omega)).trans
      (atA ▸ Function.update_of_ne (by omega : i≠d) _ _))
  · have ops := r.charge
    rw [atA] at ops
    change b.fieldOps ≤ s.fieldOps+0+IPTCost.denseGcdCount (d+1) at ops
    rw [divR.charge]
    change b.fieldOps+_+_ ≤ _
    dsimp only [d] at *; omega
  · have space := r.space
    rw [atA] at space
    change b.fieldSpace ≤ max (max s.fieldSpace (d+1)) (11*d+3) at space
    exact divR.space.trans (by change max b.fieldSpace (11*d+4) ≤ _; dsimp only [d] at *; omega)

end ANTLocal.Ch20.FastFactor
end
