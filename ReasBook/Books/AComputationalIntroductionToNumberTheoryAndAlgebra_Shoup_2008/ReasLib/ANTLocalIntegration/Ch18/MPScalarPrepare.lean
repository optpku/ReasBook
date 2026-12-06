/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPScalarCall
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPRoundPath
import Mathlib.Tactic

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
open ANTLocal.Ch20.Berlekamp.Handoff
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F]

/-- Find the real dense width in the protected odd sample bank. The zero
polynomial retains width one, so no nonexistent leading coefficient is read. -/
def widthCode (e ret : ℕ) : FieldRAM.Program :=
  [.branchNatEq 113 195 ret (e+1),.natSub 115 113 195,.natAdd 117 115 115,
    .natAdd 117 117 109,.branchFieldZero 117 (e+5) ret,.natSub 113 113 195,.jump e]

private theorem width_one (P : Program) (e ret cap A w : ℕ) (s : State F) (p : F[X])
    (loc : Placed P e (deterministic (widthCode e ret)))
    (pc : s.pc=e) (live : s.status=.running)
    (one : s.naturals 195=1) (base : s.naturals 109=A)
    (cursor : s.naturals 113=w+1) (width : p.natDegree<w) (pos : 0<w)
    (input : s.fields (A+2*w)=p.coeff w) (room : s.fieldSpace≤cap) (fit : A+2*w<cap) :
    ∃ z, DetPath P s z 7 ∧ z.pc=e ∧ z.status=.running ∧ z.naturals 113=w ∧
      z.fields=s.fields ∧
      (∀ i, i≠113 → i≠115 → i≠117 → z.naturals i=s.naturals i) ∧
      z.fieldOps=s.fieldOps+1 ∧ z.fieldSpace≤cap := by
  have f0 : P[e]?=some (det (.branchNatEq 113 195 ret (e+1))) := by
    simpa [widthCode,deterministic] using loc 0 (by change 0<7;decide)
  let a:State F:={s with pc:=e+1}
  have first:DetPath P s a 1 := by
    apply DetPath.one (pc ▸ f0)
    rw [FieldRAM.step,if_neg (not_not_intro live),det_fetch (pc ▸ f0)]
    simp [cursor,one,show w≠0 by omega,pc,a]
  let cs:List NatCommand := [.sub 115 113 195,.add 117 115 115,.add 117 117 109]
  have ctl:Placed P (e+1) (controlCode cs) := by
    intro i hi
    change i<3 at hi
    have f:=loc (i+1) (by change i+1<7;omega)
    interval_cases i <;> simpa [widthCode,deterministic,cs,controlCode,det,NatCommand.emit,Nat.add_assoc] using f
  let b:=controlState cs a
  have mid:DetPath P a b 3 := control_run P (e+1) cs a ctl rfl live
  have bp:b.pc=e+4 := by simp [b,a,cs,controlState,NatCommand.apply,Nat.add_assoc]
  have ba:b.naturals 117=A+2*w := by
    simp [b,a,cs,controlState,NatCommand.apply,NatCommand.effect,cursor,one,base];omega
  have b113:b.naturals 113=w+1 := by simp [b,a,cs,controlState,NatCommand.apply,NatCommand.effect,cursor]
  have b195:b.naturals 195=1 := by simp [b,a,cs,controlState,NatCommand.apply,NatCommand.effect,one]
  have bf:b.fields=s.fields := (controlledState_frame cs a).2.2.1
  have bo:b.fieldOps=s.fieldOps := (controlledState_frame cs a).2.2.2.1
  have bs:b.fieldSpace=s.fieldSpace := (controlledState_frame cs a).2.2.2.2
  have bl:b.status=.running := live
  have bn (i : ℕ) (h1:i≠115) (h2:i≠117):b.naturals i=s.naturals i := by
    simp [b,a,cs,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne h1,Function.update_of_ne h2]
  have f4:P[b.pc]?=some (det (.branchFieldZero 117 (e+5) ret)) := by
    rw [bp];exact loc 4 (by change 4<7;decide)
  let c:=FieldRAM.touch {b with pc:=e+5,fieldOps:=b.fieldOps+1} [A+2*w]
  have test:DetPath P b c 1 := by
    apply DetPath.one f4
    simp [FieldRAM.step,bl,det_fetch f4,ba,bf,input,coeff_eq_zero_of_natDegree_lt width,c]
  have cp:c.pc=e+5 := rfl
  have cl:c.status=.running := bl
  have f5:P[c.pc]?=some (det (.natSub 113 113 195)) := by rw [cp];exact loc 5 (by change 5<7;decide)
  let d:=FieldRAM.nextNat c 113 w
  have dec:DetPath P c d 1 := by
    apply DetPath.one f5
    rw [FieldRAM.step,if_neg (not_not_intro cl),det_fetch f5]
    simp [c,FieldRAM.touch,b113,b195,d]
  have dp:d.pc=e+6 := by change e+5+1=e+6;omega
  have f6:P[d.pc]?=some (det (.jump e)) := by rw [dp];exact loc 6 (by change 6<7;decide)
  let z:State F:={d with pc:=e}
  have last:DetPath P d z 1 := by apply DetPath.one f6; simp [FieldRAM.step,show d.status=.running from cl,det_fetch f6,z]
  refine ⟨z,first.trans (mid.trans (test.trans (dec.trans last))),rfl,cl,?_,bf,?_,?_,?_⟩
  · change Function.update c.naturals 113 w 113=w;simp
  · intro i h0 h1 h2
    change Function.update c.naturals 113 w i=s.naturals i
    rw [Function.update_of_ne h0]
    exact bn i h1 h2
  · change b.fieldOps+1=s.fieldOps+1;rw [bo]
  · change max b.fieldSpace (A+2*w+1)≤cap
    rw [bs];omega

private theorem width_finish (P : Program) (e ret cap A : ℕ) (s : State F) (p : F[X])
    (loc : Placed P e (deterministic (widthCode e ret)))
    (pc : s.pc=e) (live : s.status=.running)
    (one : s.naturals 195=1) (base : s.naturals 109=A)
    (cursor : s.naturals 113=p.natDegree+1)
    (input : 0 < p.natDegree → s.fields (A+2*p.natDegree)=p.coeff p.natDegree)
    (room : s.fieldSpace≤cap) (fit : A+2*p.natDegree<cap) :
    ∃ n z, DetPath P s z n ∧ z.pc=ret ∧ z.status=.running ∧
      z.naturals 113=p.natDegree+1 ∧ z.fields=s.fields ∧
      (∀ i, i≠115 → i≠117 → z.naturals i=s.naturals i) ∧
      z.fieldOps≤s.fieldOps+1 ∧ z.fieldSpace≤cap := by
  let D:=RandomFieldRAM.deterministicCode P
  have fetchAt :=  placed_code loc
  have f0 : D[e]?=some (.branchNatEq 113 195 ret (e+1)) := by simpa [widthCode] using fetchAt 0 (by simp [widthCode])
  by_cases deg : p.natDegree=0
  · have tick : FieldRAM.step D s={s with pc:=ret} := by simp [FieldRAM.step,pc,live,f0,cursor,one,deg]
    have path : DetPath P s {s with pc:=ret} 1 := by
      have pr := path_of_running P s 1 (by change (FieldRAM.step D s).status=.running; rw [tick];exact live)
      change DetPath P s (FieldRAM.step D s) 1 at pr
      rw [tick] at pr
      exact pr
    exact ⟨1,_,path,rfl,live,cursor,rfl,fun _ _ _ => rfl,by change s.fieldOps ≤ s.fieldOps+1; omega,room⟩
  have pn : p≠0 := fun h => deg (by simp [h])
  have pivot : s.fields (A+2*p.natDegree)≠0 := by rw [input (by omega),coeff_natDegree];exact leadingCoeff_ne_zero.mpr pn
  have f1 : D[e+1]?=some (.natSub 115 113 195) := fetchAt 1 (by simp [widthCode])
  have f2 : D[e+2]?=some (.natAdd 117 115 115) := fetchAt 2 (by simp [widthCode])
  have f3 : D[e+3]?=some (.natAdd 117 117 109) := fetchAt 3 (by simp [widthCode])
  have f4 : D[e+4]?=some (.branchFieldZero 117 (e+5) ret) := fetchAt 4 (by simp [widthCode])
  let z := (FieldRAM.step D)^[5] s
  have facts : z.pc=ret ∧ z.status=.running ∧ z.naturals 113=p.natDegree+1 ∧ z.fields=s.fields ∧
      (∀ i, i≠115 → i≠117 → z.naturals i=s.naturals i) ∧
      z.fieldOps≤s.fieldOps+1 ∧ z.fieldSpace≤cap := by
    dsimp only [z]
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
    simp [FieldRAM.step,pc,live,f0,f1,f2,f3,f4,cursor,one,base,FieldRAM.nextNat,deg,
      show p.natDegree+p.natDegree+A=A+2*p.natDegree by omega,pivot,FieldRAM.touch]
    refine ⟨?_,by omega⟩
    intro i a b
    simp [Function.update_of_ne a,Function.update_of_ne b]
  exact ⟨5,z,path_of_running P s 5 facts.2.1,facts⟩

/-- A complete descending coefficient scan, with explicit instruction trace
and a linear bound on the number of zero tests. -/
theorem sample_width (P : Program) (e ret cap A W : ℕ) (s : State F) (p : F[X])
    (loc : Placed P e (deterministic (widthCode e ret)))
    (pc : s.pc=e) (live : s.status=.running)
    (one : s.naturals 195=1) (base : s.naturals 109=A)
    (cursor : s.naturals 113=W) (width : p.natDegree<W)
    (input : ∀ i<W, 0 < i → s.fields (A+2*i)=p.coeff i)
    (room : s.fieldSpace≤cap) (fit : A+2*W≤cap) :
    ∃ n z, DetPath P s z n ∧ z.pc=ret ∧ z.status=.running ∧
      z.naturals 113=p.natDegree+1 ∧ z.fields=s.fields ∧
      (∀ i, i≠113 → i≠115 → i≠117 → z.naturals i=s.naturals i) ∧
      z.fieldOps≤s.fieldOps+W ∧ z.fieldSpace≤cap := by
  suffices go : ∀ gap (s : State F), s.pc=e → s.status=.running → s.naturals 195=1 →
      s.naturals 109=A → s.naturals 113=p.natDegree+1+gap →
      (∀ i<p.natDegree+1+gap, 0 < i → s.fields (A+2*i)=p.coeff i) →
      s.fieldSpace≤cap → A+2*(p.natDegree+1+gap)≤cap →
      ∃ n z, DetPath P s z n ∧ z.pc=ret ∧ z.status=.running ∧
        z.naturals 113=p.natDegree+1 ∧ z.fields=s.fields ∧
        (∀ i, i≠113 → i≠115 → i≠117 → z.naturals i=s.naturals i) ∧
        z.fieldOps≤s.fieldOps+gap+1 ∧ z.fieldSpace≤cap by
    have eq : p.natDegree+1+(W-(p.natDegree+1))=W := by omega
    obtain ⟨n,z,h,pc,lv,cur,fs,ns,cost,sp⟩ := go (W-(p.natDegree+1)) s pc live one base
      (by rw [eq];exact cursor) (by rw [eq];exact input) room (by rw [eq];exact fit)
    exact ⟨n,z,h,pc,lv,cur,fs,ns,by omega,sp⟩
  intro gap
  induction gap with
  | zero =>
    intro s pc lv one base cur src sp cap'
    obtain ⟨n,z,path,pc,lv,cur,fs,ns,cost,sp⟩ := width_finish P e ret cap A s p loc pc lv one base
      (by simpa using cur) (src _ (by omega)) sp (by omega)
    exact ⟨n,z,path,pc,lv,cur,fs,fun i _ a b => ns i a b,by simpa using cost,sp⟩
  | succ gap ih =>
    intro s pc lv one base cur src sp cap'
    let w:=p.natDegree+1+gap
    obtain ⟨v,path,pc',lv',cur',fs',ns',cost',sp'⟩ := width_one P e ret cap A w s p loc pc lv one base
      (by dsimp [w];omega) (by dsimp [w];omega) (by dsimp [w];omega)
      (src w (by dsimp [w];omega) (by dsimp [w];omega)) sp (by dsimp [w];omega)
    obtain ⟨n,z,rest,pc'',lv'',cur'',fs'',ns'',cost'',sp''⟩ := ih v pc' lv'
      ((ns' 195 (by simp [widthCode]) (by simp [widthCode]) (by simp [widthCode])).trans one)
      ((ns' 109 (by simp [widthCode]) (by simp [widthCode]) (by simp [widthCode])).trans base) cur'
      (fun i hi pos => by rw [fs'];exact src i (by omega) pos) sp' (by dsimp [w] at *;omega)
    exact ⟨7+n,z,path.trans rest,pc'',lv'',cur'',fs''.trans fs',
      fun i a b c => (ns'' i a b c).trans (ns' i a b c),by omega,sp''⟩

end ANTLocal.Ch18.MPReal
end
