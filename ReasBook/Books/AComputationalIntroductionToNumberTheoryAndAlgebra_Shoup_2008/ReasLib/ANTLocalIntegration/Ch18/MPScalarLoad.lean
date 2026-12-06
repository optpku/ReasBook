/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPScalarPrepare
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPScalarClear
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPScalarInputModel

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
open ANTLocal.Ch20.Berlekamp.Handoff
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F]

def scalarSetup : List NatCommand :=
  [.constant 120 12,.mul 90 157 120,.constant 91 0,.constant 92 0,.constant 93 0,
   .constant 94 2,.constant 95 1,.constant 96 0,.add 111 199 199,
   .constant 121 6,.mul 109 157 121,.add 109 109 195]

def scalarCopySetup : List NatCommand :=
  [.add 90 111 193,.add 91 109 193,.constant 92 2,.add 93 111 195,.add 93 93 93]

def scalarPrefix (e : ℕ) : Program :=
  controlCode scalarSetup ++
  (deterministic (MPArray.code (.constant 0) false false (e+12) (e+18)) ++
  (controlCode [.add 93 111 111] ++
  ([det (.fieldConst 93 1)] ++
  (controlCode scalarCopySetup ++
   deterministic (MPArray.code .copy false false (e+25) (e+31))))))

@[simp] theorem scalarPrefix_length (e : ℕ) : (scalarPrefix e).length=31 := by rfl

/-- Actual clearing and copying into the virtual even tape, while preserving
the source samples and all caller metadata in odd locations. -/
theorem scalar_prefix (P : Program) (e S K : ℕ) (st : State F) (z : ℕ → F)
    (loc : Placed P e (scalarPrefix e)) (pc : st.pc=e) (live : st.status=.running)
    (rs : st.naturals 157=S) (rk : st.naturals 199=K)
    (zero : st.naturals 193=0) (one : st.naturals 195=1)
    (positive : 0 < S) (fit : 4*K+4 ≤ S) (room : st.fieldSpace ≤ 24*S)
    (memory : FiniteMemory st)
    (samples : ∀ i < 2*K, st.fields (6*S+1+2*i)=(MPScalar.reversedSamples K z).coeff i) :
    ∃ n u, DetPath P st u n ∧ u.pc=e+31 ∧ u.status=.running ∧
      u.naturals 111=2*K ∧ u.naturals 109=6*S+1 ∧
      (∀ j, 151 ≤ j → u.naturals j=st.naturals j) ∧
      (∀ j, u.fields (oddCell j)=st.fields (oddCell j)) ∧
      (∀ i, u.fields (evenCell i)=(FieldRAM.initial (polynomialInput []
        [(X:F[X])^(2*K),MPScalar.reversedSamples K z])).fields i) ∧
      u.fieldOps=st.fieldOps ∧ u.fieldSpace ≤ 24*S := by
  obtain ⟨l0,lrest⟩ := placed_append loc
  obtain ⟨l1,lrest⟩ := placed_append lrest
  obtain ⟨l2,lrest⟩ := placed_append lrest
  obtain ⟨l3,lrest⟩ := placed_append lrest
  obtain ⟨l4,l5⟩ := placed_append lrest
  have l0' : Placed P e (controlCode scalarSetup) := l0
  have l1' : Placed P (e+12) (deterministic (MPArray.code (.constant 0) false false (e+12) (e+18))) := by simpa [scalarSetup,controlCode] using l1
  have l2' : Placed P (e+18) (controlCode [.add 93 111 111]) := by simpa [scalarSetup,controlCode,deterministic,MPArray.code,Nat.add_assoc] using l2
  have l3' : P[e+19]?=some (det (.fieldConst 93 1)) := by
    have f:=l3 0 (by simp)
    simpa [scalarSetup,controlCode,deterministic,MPArray.code,Nat.add_assoc] using f
  have l4' : Placed P (e+20) (controlCode scalarCopySetup) := by simpa [scalarSetup,controlCode,deterministic,MPArray.code,Nat.add_assoc] using l4
  have l5' : Placed P (e+25) (deterministic (MPArray.code .copy false false (e+25) (e+31))) := by
    simpa [scalarSetup,scalarCopySetup,controlCode,deterministic,MPArray.code,Nat.add_assoc] using l5
  let a:=controlState scalarSetup st
  have pa:DetPath P st a 12 := control_run P e scalarSetup st l0' pc live
  have ar : a.naturals 111=2*K ∧ a.naturals 109=6*S+1 ∧
      (∀ j, 151 ≤ j → a.naturals j=st.naturals j) := by
    simp [a,scalarSetup,controlState,NatCommand.apply,NatCommand.effect,rk,rs,one]
    refine ⟨by omega,by omega,?_⟩
    intro j large
    simp (disch:=omega) [Function.update_of_ne]
  have af : a.fields=st.fields := (controlledState_frame scalarSetup st).2.2.1
  have ao : a.fieldOps=st.fieldOps := (controlledState_frame scalarSetup st).2.2.2.1
  have asp : a.fieldSpace=st.fieldSpace := (controlledState_frame scalarSetup st).2.2.2.2
  have ap : a.pc=e+12 := by
    have h := (controlledState_frame scalarSetup st).1
    change a.pc=st.pc+12 at h
    omega
  have al : a.status=.running := (controlledState_frame scalarSetup st).2.1.trans live
  let D:=RandomFieldRAM.deterministicCode P
  have clearLoc : MPArray.placed D (.constant 0) false false (e+12) (e+18) := placed_code l1'
  have ready : MPArray.At a (e+12) 0 0 0 2 (12*S) := by
    constructor
    · exact ap
    · exact al
    all_goals simp [a,scalarSetup,controlState,NatCommand.apply,NatCommand.effect,rs,Nat.mul_comm]
  let b:=(FieldRAM.step D)^[6*(12*S)+1] a
  obtain ⟨bp,bl,bval,bfields,bregs,bo,bs⟩ := MPArray.array_run D (.constant 0) false false
    (e+12) (e+18) a (fun _ => 0) (fun i => 2*i) 0 2 (12*S) (24*S) clearLoc ready
    (by rw [asp];exact room) (fun i hi => by constructor <;> omega)
    (fun _ _ => rfl) (fun i _ => by simp [MPArray.shift];omega)
    (by intro h;cases h) (by intro i hi j hj eq;omega)
  change b.pc=e+18 at bp
  change b.fieldOps=a.fieldOps at bo
  change b.fieldSpace ≤ 24*S at bs
  have pb:DetPath P a b (6*(12*S)+1) := path_of_running P a _ bl
  have beven (i : ℕ):b.fields (2*i)=0 := by
    by_cases small:i < 12*S
    · simpa only [MPArray.valueAt,Int.cast_zero] using bval i small
    · rw [bfields _ (by intro j hj eq;omega),af]
      exact memory.fields _ (by omega)
  have bodd (i : ℕ):b.fields (oddCell i)=st.fields (oddCell i) := by
    rw [bfields _ (by intro j hj;unfold oddCell;omega),af]
  have br111:b.naturals 111=2*K := (bregs 111 (by decide) (by decide) (by decide)).trans ar.1
  have br109:b.naturals 109=6*S+1 := (bregs 109 (by decide) (by decide) (by decide)).trans ar.2.1
  have br (j : ℕ) (large:151 ≤ j):b.naturals j=st.naturals j :=
    (bregs j (by omega) (by omega) (by omega)).trans (ar.2.2 j large)
  let c:=controlState [.add 93 111 111] b
  have pcc:DetPath P b c 1 := control_run P (e+18) _ b l2' bp bl
  have cp:c.pc=e+19 := by change b.pc+1=e+19;omega
  have cr:c.naturals 93=4*K := by simp [c,controlState,NatCommand.apply,NatCommand.effect,br111];omega
  let d:=FieldRAM.nextField c (4*K) 1 [] 0
  have pd:DetPath P c d 1 := by
    apply DetPath.one (cp ▸ l3')
    simp [FieldRAM.step,show c.status=.running from bl,det_fetch (cp ▸ l3'),cr,d]
  have dp:d.pc=e+20 := by change c.pc+1=e+20;omega
  have dl:d.status=.running := bl
  have df (i : ℕ):d.fields i=if i=4*K then 1 else b.fields i := by
    change Function.update b.fields (4*K) 1 i=_
    by_cases h:i=4*K <;> simp [h,Function.update_of_ne]
  have dr (j : ℕ) (large:151 ≤ j):d.naturals j=st.naturals j := by
    change Function.update b.naturals 93 (b.naturals 111+b.naturals 111) j=_
    rw [Function.update_of_ne (by omega)];exact br j large
  have d111:d.naturals 111=2*K := by change Function.update b.naturals 93 (b.naturals 111+b.naturals 111) 111=_;simpa using br111
  have d109:d.naturals 109=6*S+1 := by change Function.update b.naturals 93 (b.naturals 111+b.naturals 111) 109=_;simpa using br109
  have d94:d.naturals 94=2 := by
    change b.naturals 94=2
    rw [bregs 94 (by decide) (by decide) (by decide)]
    simp [a,scalarSetup,controlState,NatCommand.apply,NatCommand.effect]
  have d95:d.naturals 95=1 := by
    change b.naturals 95=1
    rw [bregs 95 (by decide) (by decide) (by decide)]
    simp [a,scalarSetup,controlState,NatCommand.apply,NatCommand.effect]
  have d96:d.naturals 96=0 := by
    change b.naturals 96=0
    rw [bregs 96 (by decide) (by decide) (by decide)]
    simp [a,scalarSetup,controlState,NatCommand.apply,NatCommand.effect]
  have ds:d.fieldSpace ≤ 24*S := by change max b.fieldSpace (4*K+1) ≤ 24*S;omega
  let v:=controlState scalarCopySetup d
  have pv:DetPath P d v 5 := control_run P (e+20) scalarCopySetup d l4' dp dl
  have vr : MPArray.At v (e+25) (6*S+1) (2*(2*K+1)) 2 2 (2*K) := by
    constructor
    · have h: v.pc=d.pc+5 := (controlledState_frame scalarCopySetup d).1
      omega
    · exact dl
    all_goals simp [v,scalarCopySetup,controlState,NatCommand.apply,NatCommand.effect,d111,d109,d94,d95,d96,
      dr 193 (by decide),dr 195 (by decide),zero,one] <;> omega
  let u:=(FieldRAM.step D)^[6*(2*K)+1] v
  obtain ⟨up,ul,uv,uf,ur,uo,us⟩ := MPArray.array_run D .copy false false (e+25) (e+31) v
    (fun i => 6*S+1+2*i) (fun i => 2*(2*K+1+i)) 2 2 (2*K) (24*S) (placed_code l5') vr
    ds (fun i hi => by constructor <;> omega)
    (fun i _ => by simp [MPArray.shift];omega) (fun i _ => by simp [MPArray.shift];omega)
    (by intro _ i hi j hj;omega) (by intro i hi j hj eq;omega)
  have pu:DetPath P v u (6*(2*K)+1) := path_of_running P v _ ul
  have vf:v.fields=d.fields := (controlledState_frame scalarCopySetup d).2.2.1
  have vn (j : ℕ) (h0:j ≠ 90) (h1:j ≠ 91) (h2:j ≠ 92) (h3:j ≠ 93):v.naturals j=d.naturals j := by
    simp [v,scalarCopySetup,controlState,NatCommand.apply,NatCommand.effect,
      Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3]
  refine ⟨_,u,pa.trans (pb.trans (pcc.trans (pd.trans (pv.trans pu)))),up,ul,?_,?_,?_,?_,?_,?_,us⟩
  · exact (ur _ (by decide) (by decide) (by decide)).trans ((vn _ (by decide) (by decide) (by decide) (by decide)).trans d111)
  · exact (ur _ (by decide) (by decide) (by decide)).trans ((vn _ (by decide) (by decide) (by decide) (by decide)).trans d109)
  · intro j hj
    exact (ur _ (by omega) (by omega) (by omega)).trans ((vn _ (by omega) (by omega) (by omega) (by omega)).trans (dr j hj))
  · intro j
    rw [uf _ (by intro i hi;unfold oddCell;omega),vf,df,if_neg (by unfold oddCell;omega),bodd]
  · apply scalar_fields
    · intro i hi
      rw [uf _ (by intro j hj;omega),vf,df,beven]
      by_cases same:i=2*K
      · subst i;simp [show 2*(2*K)=4*K by omega]
      · have ne:2*i ≠ 4*K := by omega
        simp [same,ne]
    · intro i hi
      rw [uv i hi]
      change v.fields (6*S+1+2*i)=_
      rw [vf,df,if_neg (by omega)]
      have eq:6*S+1+2*i=oddCell (3*S+i) := by unfold oddCell;omega
      rw [eq,bodd,←eq]
      exact samples i hi
    · intro i hi
      rw [uf _ (by intro j hj;omega),vf,df,if_neg (by omega),beven]
  · exact uo.trans (by change d.fieldOps=st.fieldOps;change b.fieldOps+0=st.fieldOps;simpa using bo.trans ao)

end ANTLocal.Ch18.MPReal
end
