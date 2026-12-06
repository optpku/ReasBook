/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RadicalProduct
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_6_1
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.MultiplicityProbe
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.FrobeniusMachine
open GaussianMachine Polynomial

def scanPorts : List NatCommand := [.constant 6 0,.constant 7 1,.add 3 8 6,.add 4 10 6]

def probe (entry yes no : ℕ) : Program :=
  deterministic (monicReductionCode entry) ++ controlCode scanPorts ++
    deterministic (b1ScanWidthCode (entry+24) yes no)

private theorem run_iterate {F : Type*} [Field F] (P : FieldRAM.Program) (I : FieldRAM.Input F) (t n : ℕ) :
    FieldRAM.run P I (t+n)=(FieldRAM.step P)^[n] (FieldRAM.run P I t) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',←ih,←FieldRAM.run,Nat.add_succ]

attribute [local irreducible] FieldRAM.run

open scoped Classical in
/-- Divisibility of a square-free block by a proposed irreducible is tested on
actual RAM cells by monic reduction and a descending zero scan. The branch is
exact on every finite field, including when the remainder is identically zero. -/
theorem probe_run {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t entry yes no d B U w T S : ℕ) (a p : F[X]) (loc : Placed P entry (probe entry yes no))
    (pc : (FieldRAM.run (RandomFieldRAM.deterministicCode P) I t).pc=entry)
    (go : (FieldRAM.run (RandomFieldRAM.deterministicCode P) I t).status=.running)
    (hd : (FieldRAM.run (RandomFieldRAM.deterministicCode P) I t).naturals 8=d)
    (hB : (FieldRAM.run (RandomFieldRAM.deterministicCode P) I t).naturals 9=B)
    (hU : (FieldRAM.run (RandomFieldRAM.deterministicCode P) I t).naturals 10=U)
    (hw : (FieldRAM.run (RandomFieldRAM.deterministicCode P) I t).naturals 11=w)
    (hT : (FieldRAM.run (RandomFieldRAM.deterministicCode P) I t).naturals 5=T)
    (hS : (FieldRAM.run (RandomFieldRAM.deterministicCode P) I t).naturals 12=S)
    (hm : p.Monic) (degree : p.natDegree=d) (aw : a.degree<(w:ℕ)) (dw : d≤w)
    (apart : B+d+1≤U) (fitsT : U+w≤T) (fitsS : U+w≤S) (sep : T≠S)
    (room : U+d ≤ (FieldRAM.run (RandomFieldRAM.deterministicCode P) I t).fieldSpace)
    (data : ∀ k<w,(FieldRAM.run (RandomFieldRAM.deterministicCode P) I t).fields (U+k)=a.coeff k)
    (base : ∀ k<d,(FieldRAM.run (RandomFieldRAM.deterministicCode P) I t).fields (B+k)=p.coeff k) :
    ∃ dt, let s := FieldRAM.run (RandomFieldRAM.deterministicCode P) I t
          let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+dt)
          z.pc=(if p∣a then yes else no) ∧ z.status=.running ∧
          z.fieldOps≤s.fieldOps+(2*d*(w-d)+d) ∧
          z.fieldSpace≤max s.fieldSpace (max (T+1) (S+1)) ∧
          (∀ x, x≠T → x≠S → (x<U ∨ U+w≤x) → z.fields x=s.fields x) := by
  classical
  let raw := RandomFieldRAM.deterministicCode P
  obtain ⟨reduce,rest⟩ := placed_append (xs:=deterministic (monicReductionCode entry))
    (ys:=controlCode scanPorts ++ deterministic (b1ScanWidthCode (entry+24) yes no))
    (by simpa only [probe,List.append_assoc] using loc)
  obtain ⟨ports,scan⟩ := placed_append rest
  change Placed P (entry+20) _ at ports
  change Placed P (entry+24) _ at scan
  have redAt (i) (hi : i<20) : raw[entry+i]?=(monicReductionCode entry)[i]? := by
    have hi' : i<(monicReductionCode entry).length := hi
    have hit := List.getElem?_eq_getElem hi'
    rw [hit];exact det_fetch (placed_det reduce hit)
  have scanAt (i) (hi : i<6) : raw[(entry+24)+i]?=(b1ScanWidthCode (entry+24) yes no)[i]? := by
    have hi' : i<(b1ScanWidthCode (entry+24) yes no).length := hi
    have hit := List.getElem?_eq_getElem hi'
    rw [hit];exact det_fetch (placed_det scan hit)
  obtain ⟨ep,live,ops,space,rem,frame,nd,_,nu,_,_,_⟩ := monicReduction_correct raw I t entry
    d B U w T S a p redAt pc go hd hB hU hw hT hS hm degree aw dw apart fitsT fitsS sep data base
  let r := a%ₘp
  let length := if r=0 then 0 else r.natDegree+1
  have small : length≤d := by
    by_cases zr : r=0
    · simp [length,zr]
    · have h' : r.degree<p.degree := degree_modByMonic_lt _ hm
      rw [degree_eq_natDegree zr,degree_eq_natDegree hm.ne_zero] at h'
      have : r.natDegree<p.natDegree := by exact_mod_cast h'
      simp [length,zr];omega
  let t1 := t+3+(w-d)*(11+7*d)+1
  let y := FieldRAM.run raw I t1
  let z := controlState scanPorts y
  have yup : y.pc=entry+20 := ep
  have yg : y.status=.running := live
  have ppath := control_run P (entry+20) scanPorts y ports yup yg
  have atZ : FieldRAM.run raw I (t1+4)=z := RadicalProduct.advance_path I ppath rfl
  have zpc : z.pc=entry+24 := by change y.pc+1+1+1+1=_;rw [yup]
  have z3 : z.naturals 3=d := by
    have e : y.naturals 8=d:=nd
    simp [z,scanPorts,controlState,NatCommand.apply,NatCommand.effect,e]
  have z4 : z.naturals 4=U := by
    have e : y.naturals 10=U:=nu
    simp [z,scanPorts,controlState,NatCommand.apply,NatCommand.effect,e]
  have zroom : U+d≤z.fieldSpace := by
    have mono := fieldSpace_run_mono raw I t (3+(w-d)*(11+7*d)+1)
    change U+d≤(FieldRAM.run raw I t1).fieldSpace
    simpa only [t1,Nat.add_assoc] using room.trans mono
  have above (j) (hj : length≤j) (jlt : j<d) : z.fields (U+j)=0 := by
    rw [show z.fields (U+j)=r.coeff j from rem j (by omega)]
    by_cases zr : r=0
    · simp [zr]
    · apply coeff_eq_zero_of_natDegree_lt
      simpa [length,zr] using hj
  have final (pos : 0<length) : z.fields (U+(length-1))≠0 := by
    rw [show z.fields (U+(length-1))=r.coeff (length-1) from rem _ (by omega)]
    by_cases zr : r=0
    · simp [length,zr] at pos
    · simpa [length,zr,coeff_natDegree] using (leadingCoeff_ne_zero.mpr zr)
  obtain ⟨halt,alive,_,_,fields,peak,charge⟩ := b1ScanWidth_executes raw (entry+24) yes no U d length z
    scanAt zpc yg z3 z4 rfl rfl small zroom above final
  let n := 6*(d-length)+(if length=0 then 1 else 4)
  let dt := 3+(w-d)*(11+7*d)+1+4+n
  have arrived : FieldRAM.run raw I (t+dt)=(FieldRAM.step raw)^[n] z := by
    dsimp only [dt];rw [show t+(3+(w-d)*(11+7*d)+1+4+n)=t1+4+n by dsimp [t1];omega,
      run_iterate,atZ]
  have zero : length=0 ↔ p∣a := by simp [length,r,modByMonic_eq_zero_iff_dvd hm]
  refine ⟨dt,?_⟩
  change (FieldRAM.run raw I (t+dt)).pc=_ ∧ _
  rw [arrived]
  change ((FieldRAM.step raw)^[n] z).pc=(if length=0 then yes else no) at halt
  refine ⟨halt.trans (if_congr zero rfl rfl),alive,?_,?_,?_⟩
  · change _≤ (FieldRAM.run raw I t).fieldOps+(2*d*(w-d)+d)
    have eq : z.fieldOps=(FieldRAM.run raw I t).fieldOps+2*d*(w-d) := ops
    exact charge.trans (by rw [eq,Nat.add_assoc])
  · exact peak.le.trans space
  · intro i h1 h2 hi
    exact (congrFun fields i).trans (frame i h1 h2 hi)

end ANTLocal.Ch20.Berlekamp.MultiplicityProbe
end
