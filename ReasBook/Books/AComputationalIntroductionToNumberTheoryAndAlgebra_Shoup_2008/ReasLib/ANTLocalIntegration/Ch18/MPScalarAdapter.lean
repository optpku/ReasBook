/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPScalarLoad

@[expose] public section
set_option maxRecDepth 6000
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
open ANTLocal.Ch20.Berlekamp.Handoff
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F]

def scalarSuffix (e ret : ℕ) : Program :=
  controlCode [.add 113 111 193] ++
  (deterministic [.branchNatEq 113 193 (e+2) (e+3),.natConst 113 1] ++
  (deterministic (widthCode (e+3) (e+10)) ++
  (controlCode (resetEven 256) ++
  (controlCode [.add 0 111 195,.add 2 113 193] ++ [det (.jump ret)]))))

def scalarPrepareCode (e ret : ℕ) : Program := scalarPrefix e ++ scalarSuffix (e+31) ret

@[simp] theorem scalarPrepareCode_length (e ret : ℕ) : (scalarPrepareCode e ret).length=300 := by
  simp [scalarPrepareCode,scalarSuffix,controlCode,deterministic,widthCode]

/-- Real input adapter for the scalar recovery routine. No field arithmetic
is hidden in a memory update: all cells are initialized or copied by the
listed instructions, and the only charged work is the coefficient scan. -/
theorem scalar_prepare (P : Program) (e ret resume S K : ℕ) (st : State F) (z : ℕ → F)
    (loc : Placed P e (scalarPrepareCode e ret)) (pc : st.pc=e) (live : st.status=.running)
    (rs : st.naturals 157=S) (rk : st.naturals 199=K)
    (zero : st.naturals 193=0) (one : st.naturals 195=1)
    (positive : 0 < S) (fit : 4*K+4 ≤ S) (room : st.fieldSpace ≤ 24*S)
    (memory : FiniteMemory st) (upper : ∀ j, 512 ≤ j → st.naturals j=0)
    (samples : ∀ i < 2*K, st.fields (6*S+1+2*i)=(MPScalar.reversedSamples K z).coeff i) :
    ∃ n u kn kf, DetPath P st u n ∧
      Banked ret resume (24*S) kn kf
        (FieldRAM.initial (polynomialInput [] [(X:F[X])^(2*K),MPScalar.reversedSamples K z]))
        {u with fieldOps:=0} ∧
      (∀ j, 151 ≤ j → Odd j → u.naturals j=st.naturals j) ∧
      (∀ j, u.fields (oddCell j)=st.fields (oddCell j)) ∧
      u.fieldOps ≤ st.fieldOps+2*K+1 ∧ u.fieldSpace ≤ 24*S := by
  classical
  obtain ⟨prefixLoc,suffix⟩ := placed_append loc
  have suffix' : Placed P (e+31) (scalarSuffix (e+31) ret) := by simpa using suffix
  obtain ⟨n,a,pa,ap,al,a111,a109,an,af,ae,ao,asp⟩ :=
    scalar_prefix P e S K st z prefixLoc pc live rs rk zero one positive fit room memory samples
  obtain ⟨l0,lrest⟩ := placed_append suffix'
  obtain ⟨l1,lrest⟩ := placed_append lrest
  obtain ⟨l2,lrest⟩ := placed_append lrest
  obtain ⟨l3,lrest⟩ := placed_append lrest
  obtain ⟨l4,l5⟩ := placed_append lrest
  have l0' : Placed P (e+31) (controlCode [.add 113 111 193]) := l0
  have l2' : Placed P (e+34) (deterministic (widthCode (e+34) (e+41))) := by
    simpa [controlCode,deterministic,Nat.add_assoc] using l2
  have l3' : Placed P (e+41) (controlCode (resetEven 256)) := by
    simpa [controlCode,deterministic,widthCode,Nat.add_assoc] using l3
  have l4' : Placed P (e+297) (controlCode [.add 0 111 195,.add 2 113 193]) := by
    simpa [controlCode,deterministic,widthCode,Nat.add_assoc] using l4
  have l5' : P[e+299]?=some (det (.jump ret)) := by
    have f:=l5 0 (by simp)
    simpa [controlCode,deterministic,widthCode,Nat.add_assoc] using f
  let b:=controlState [.add 113 111 193] a
  have pb:DetPath P a b 1 := control_run P (e+31) _ a l0' ap al
  have bp:b.pc=e+32 := by change a.pc+1=e+32;omega
  have b113:b.naturals 113=2*K := by
    simp [b,controlState,NatCommand.apply,NatCommand.effect,a111,an 193 (by decide),zero]
  have b193:b.naturals 193=0 := by
    simp [b,controlState,NatCommand.apply,NatCommand.effect,an 193 (by decide),zero]
  let W:=max 1 (2*K)
  let c:State F:={b with pc:=e+34,naturals:=Function.update b.naturals 113 W}
  have pcC:∃ ticks, DetPath P b c ticks := by
    have f0:P[e+32]?=some (det (.branchNatEq 113 193 (e+33) (e+34))) := by
      have f:=l1 0 (by simp [deterministic])
      simpa [controlCode,deterministic,Nat.add_assoc] using f
    have f1:P[e+33]?=some (det (.natConst 113 1)) := by
      have f:=l1 1 (by simp [deterministic])
      simpa [controlCode,deterministic,Nat.add_assoc] using f
    by_cases zeroK:K=0
    · let d:State F:={b with pc:=e+33}
      have p0:DetPath P b d 1 := by
        apply DetPath.one (bp ▸ f0)
        rw [FieldRAM.step,if_neg (not_not_intro (show b.status=.running from al)),det_fetch (bp ▸ f0)]
        simp [b113,b193,zeroK,d]
      have p1:DetPath P d c 1 := by
        apply DetPath.one f1
        rw [FieldRAM.step,if_neg (not_not_intro (show d.status=.running from al)),det_fetch f1]
        simp [FieldRAM.nextNat,d,c,W,zeroK,Nat.add_assoc]
      exact ⟨2,p0.trans p1⟩
    · have eq:c={b with pc:=e+34} := by
        have h:W=b.naturals 113 := by rw [b113];dsimp [W];omega
        simp [c,h]
      refine ⟨1,?_⟩
      rw [eq]
      apply DetPath.one (bp ▸ f0)
      rw [FieldRAM.step,if_neg (not_not_intro (show b.status=.running from al)),det_fetch (bp ▸ f0)]
      simp [b113,b193,zeroK]
  obtain ⟨tC,pcC⟩ := pcC
  have cf:c.fields=a.fields := rfl
  have cn (j:ℕ) (ne:j ≠ 113):c.naturals j=a.naturals j := by
    simp [c,b,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne ne]
  let H:=MPScalar.reversedSamples K z
  obtain ⟨tD,d,pd,dp,dl,d113,df,dn,dops,ds⟩ := sample_width P (e+34) (e+41) (24*S) (6*S+1) W c H l2'
    rfl al ((cn 195 (by decide)).trans ((an 195 (by decide)).trans one))
    ((cn 109 (by decide)).trans a109) (by simp [c]) (reversed_width K z)
    (by
      intro i hi ipos
      have small:i < 2*K := by dsimp [W] at hi;omega
      have eq:6*S+1+2*i=oddCell (3*S+i) := by unfold oddCell;omega
      rw [cf,eq,af,←eq]
      exact samples i small)
    asp (by dsimp [W];omega)
  have dhigh (j:ℕ) (large:151 ≤ j):d.naturals j=st.naturals j :=
    (dn j (by omega) (by omega) (by omega)).trans ((cn j (by omega)).trans (an j large))
  have d111:d.naturals 111=2*K :=
    (dn 111 (by decide) (by decide) (by decide)).trans ((cn 111 (by decide)).trans a111)
  have reset : ∃ v : State F, DetPath P d v 256 ∧ v.pc=d.pc+256 ∧ v.status=d.status ∧
      v.fields=d.fields ∧ v.fieldOps=d.fieldOps ∧ v.fieldSpace=d.fieldSpace ∧
      (∀ i, v.naturals (oddCell i)=d.naturals (oddCell i)) ∧
      (∀ i, v.naturals (evenCell i)=0) := by
    refine ⟨controlState (resetEven 256) d,?_,?_⟩
    · simpa using control_run P (e+41) (resetEven 256) d l3' dp dl
    · obtain ⟨vp,vl,vf,vo,vs,vodd⟩ := resetEven_frame 256 d
      exact ⟨vp,vl,vf,vo,vs,vodd,resetEven_all 256 d
        (fun j hj => (dhigh j (by omega)).trans (upper j (by omega)))⟩
  obtain ⟨v,pv,vp,vl,vf,vo,vs,vodd,ve⟩ := reset
  have v111:v.naturals 111=2*K := (vodd 55).trans d111
  have v113:v.naturals 113=H.natDegree+1 := (vodd 56).trans d113
  have v193:v.naturals 193=0 := (vodd 96).trans ((dhigh 193 (by decide)).trans zero)
  have v195:v.naturals 195=1 := (vodd 97).trans ((dhigh 195 (by decide)).trans one)
  let w:=controlState [.add 0 111 195,.add 2 113 193] v
  have pw:DetPath P v w 2 := control_run P (e+297) _ v l4' (by omega) (vl.trans dl)
  have wp:w.pc=e+299 := by
    have h: w.pc=v.pc+2 := (controlledState_frame _ v).1
    omega
  let u:State F:={w with pc:=ret}
  have pu:DetPath P w u 1 := by
    apply DetPath.one (wp ▸ l5')
    rw [FieldRAM.step,if_neg (not_not_intro (show w.status=.running from vl.trans dl)),det_fetch (wp ▸ l5')]
  have uf:u.fields=a.fields := vf.trans (df.trans cf)
  have un (j:ℕ) (h0:j ≠ 0) (h2:j ≠ 2):u.naturals j=v.naturals j := by
    simp [u,w,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne h0,Function.update_of_ne h2]
  have us:u.fieldSpace ≤ 24*S := vs.trans_le ds
  have uops:u.fieldOps=d.fieldOps := vo
  refine ⟨_,u,(fun i=>u.naturals (oddCell i)),(fun i=>u.fields (oddCell i)),
    pa.trans (pb.trans (pcC.trans (pd.trans (pv.trans (pw.trans pu))))),?_,?_,?_,?_,us⟩
  · constructor
    · rfl
    · exact vl.trans dl
    · intro i
      by_cases h0:i=0
      · subst i
        simp [u,w,controlState,NatCommand.apply,NatCommand.effect,v111,v195,
          FieldRAM.initial,polynomialInput,evenCell,natDegree_X_pow]
      · by_cases h1:i=1
        · subst i
          simp [u,w,controlState,NatCommand.apply,NatCommand.effect,v113,v193,
            FieldRAM.initial,polynomialInput,evenCell,natDegree_X_pow,H]
        · rw [un _ (by unfold evenCell;omega) (by unfold evenCell;omega),ve]
          have h:i ≥ 2 := by omega
          simp only [FieldRAM.initial,polynomialInput,List.nil_append,List.map_cons,List.map_nil]
          rw [List.getElem?_eq_none (by change 2 ≤ i;exact h)]
          rfl
    · intro i;rw [uf];exact ae i
    · intro i hi;rfl
    · intro i;rfl
    · rfl
    · exact us.trans (le_max_left _ _)
  · intro j large odd
    obtain ⟨k,hk⟩:=odd
    have eq:j=oddCell k := by unfold oddCell;omega
    rw [un j (by omega) (by omega),eq,vodd,←eq]
    exact dhigh j large
  · intro j;rw [uf];exact af j
  · rw [uops]
    change d.fieldOps ≤ st.fieldOps+2*K+1
    have co:c.fieldOps=st.fieldOps := ao
    dsimp [W] at dops
    omega

end ANTLocal.Ch18.MPReal
end
