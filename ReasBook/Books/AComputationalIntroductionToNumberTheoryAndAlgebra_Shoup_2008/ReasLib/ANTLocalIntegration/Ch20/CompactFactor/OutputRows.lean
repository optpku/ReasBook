/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.Packed
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Control
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CompactFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.B2Machine

abbrev stopAdr := 432
abbrev leafCount := 433

def rowsCode (e : ℕ) : Program :=
  [det (.branchNatEq moveSrc stopAdr (e+11) (e+1)),det (.natAdd moveCount commonReg ctlZero)] ++
  (deterministic (moveCode (e+2)) ++ deterministic [.fieldConst moveDst 1,.natAdd moveDst moveDst ctlOne,.jump e])

structure RowPorts {F : Type*} (s : State F) (e k src dst stop : ℕ) : Prop where
  pc : s.pc=e
  live : s.status=.running
  si : s.naturals moveSrc=src
  di : s.naturals moveDst=dst
  endAt : s.naturals stopAdr=stop
  common : s.naturals commonReg=k
  zero : s.naturals ctlZero=0
  one : s.naturals ctlOne=1

/-- Copy the final compact rows into the public densely encoded output, including
each implicit leading one. The loop tests its actual source pointer. -/
theorem copy_rows {F : Type*} [Field F] (P : Program) (e k : ℕ) (ps : List F[X])
    (src dst : ℕ) (s : State F) (loc : Placed P e (rowsCode e))
    (ports : RowPorts s e k src dst (src+ps.length*k)) (fit : dst+ps.length*(k+1) ≤ src)
    (records : Records s src ps) (mon : ∀ p∈ps,p.Monic ∧ p.natDegree=k)
    (positive : 0 < k) :
    ∃ fuel z, DetPath P s z fuel ∧ RowPorts z (e+11) k (src+ps.length*k) (dst+ps.length*(k+1))
      (src+ps.length*k) ∧ moveFrame s z ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace (src+ps.length*k) ∧
      (∀ i (hi : i < ps.length) j, j < k+1 → z.fields (dst+i*(k+1)+j)=ps[i].coeff j) ∧
      ∀ j, j < dst ∨ dst+ps.length*(k+1) ≤ j → z.fields j=s.fields j := by
  obtain ⟨headLoc,tail⟩ := placed_append loc
  obtain ⟨copy,suffix⟩ := placed_append tail
  have br : P[e]?=some (det (.branchNatEq moveSrc stopAdr (e+11) (e+1))) := by simpa using headLoc 0 (by change 0<2;decide)
  have len : P[e+1]?=some (det (.natAdd moveCount commonReg ctlZero)) := headLoc 1 (by change 1<2;decide)
  have write : P[e+8]?=some (det (.fieldConst moveDst 1)) := suffix 0 (by change 0<3;decide)
  have next : P[e+9]?=some (det (.natAdd moveDst moveDst ctlOne)) := suffix 1 (by change 1<3;decide)
  have loop : P[e+10]?=some (det (.jump e)) := suffix 2 (by change 2<3;decide)
  induction ps generalizing src dst s with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,Nat.add_zero] at ports ⊢
    have branch := eq_branch_run P s br ports.pc ports.live
    rw [if_pos (ports.si.trans ports.endAt.symm)] at branch
    exact ⟨_,_,branch,⟨rfl,ports.live,ports.si,ports.di,ports.endAt,ports.common,ports.zero,ports.one⟩,
      fun _ _ _ _ => rfl,rfl,le_max_left _ _,by simp,fun _ _ => rfl⟩
  | cons p ps ih =>
    have hm := mon p (by simp)
    have goods (q) (hq : q∈ps) := mon q (by simp [hq])
    rcases records with ⟨_,row,remaining⟩
    rw [hm.2] at row remaining
    have stopEq : src+(p::ps).length*k=src+k+ps.length*k := by simp [Nat.succ_mul];omega
    have outEq : dst+(p::ps).length*(k+1)=dst+k+1+ps.length*(k+1) := by simp [Nat.succ_mul];omega
    have enough : dst+k+1+ps.length*(k+1) ≤ src := by simpa only [←outEq] using fit
    have branch := eq_branch_run P s br ports.pc ports.live
    rw [if_neg (by rw [ports.si,ports.endAt,stopEq];omega)] at branch
    let t := {s with pc:=e+1}
    let m := FieldRAM.nextNat t moveCount k
    have setLen : DetPath P t m 1 := DetPath.one len (by simp [t,m,FieldRAM.step,ports.live,ports.common,ports.zero,det_fetch len])
    have mp : MoveAt m (e+2) src dst k := by
      refine ⟨rfl,ports.live,?_,?_,?_,?_,?_⟩ <;>
        simp [m,t,FieldRAM.nextNat,ports.si,ports.di,ports.zero,ports.one]
    obtain ⟨u,step,atU,keep,op,room,polygon,exterior⟩ := move_run P (e+2) src dst k m copy mp (.inr (by omega))
    let v := FieldRAM.nextField u (dst+k) (1:F) [] 0
    let w := FieldRAM.nextNat v moveDst (dst+k+1)
    have pcU : u.pc=e+8 := atU.pc
    have save : DetPath P u v 1 := by
      have f : P[u.pc]?=_ := pcU.symm ▸ write
      exact DetPath.one f (by simp [v,FieldRAM.step,atU.running,det_fetch f,atU.dst])
    have pcV : v.pc=e+9 := by simp [v,FieldRAM.nextField,FieldRAM.touch,pcU]
    have inc : DetPath P v w 1 := by
      have f : P[v.pc]?=_ := pcV.symm ▸ next
      have vv : v.status=.running := atU.running
      have vd : v.naturals moveDst=dst+k := atU.dst
      have v1 : v.naturals ctlOne=1 := atU.one
      exact DetPath.one f (by simp [w,FieldRAM.step,vv,det_fetch f,vd,v1])
    have pcW : w.pc=e+10 := by simp [w,FieldRAM.nextNat,pcV]
    have again := jump_run P w loop pcW atU.running
    let z0 := {w with pc:=e}
    have early := branch.trans (setLen.trans (step.trans (save.trans (inc.trans again))))
    have rframe : moveFrame s z0 := by
      intro i x y c
      change Function.update u.naturals moveDst (dst+k+1) i=_
      rw [Function.update_of_ne y,keep i x y c]
      exact Function.update_of_ne c _ _
    have p0 : RowPorts z0 e k (src+k) (dst+k+1) ((src+k)+ps.length*k) := by
      refine ⟨rfl,atU.running,?_,?_,?_,?_,?_,?_⟩
      · change Function.update u.naturals moveDst (dst+k+1) moveSrc=_
        simpa using atU.src
      · change Function.update u.naturals moveDst (dst+k+1) moveDst=_
        simp
      · rw [←stopEq,rframe _ (by decide) (by decide) (by decide),ports.endAt]
      · exact (rframe _ (by decide) (by decide) (by decide)).trans ports.common
      · exact (rframe _ (by decide) (by decide) (by decide)).trans ports.zero
      · exact (rframe _ (by decide) (by decide) (by decide)).trans ports.one
    have beyond (j : ℕ) (hj : j < dst ∨ dst+k+1 ≤ j) : z0.fields j=s.fields j := by
      change Function.update u.fields (dst+k) (1:F) j=_
      rw [Function.update_of_ne (by omega),exterior _ (by omega)];rfl
    have nextRows : Records z0 (src+k) ps :=
      records_frame s z0 ps _ remaining (fun h hh => (goods h hh).2.symm ▸ positive)
        (fun j hj _ => beyond _ (.inr (by omega)))
        (fun j _ _ => rframe _ (by dsimp [tagAddress,moveSrc];omega)
          (by dsimp [tagAddress,moveDst];omega) (by dsimp [tagAddress,moveCount];omega))
    obtain ⟨ticks,out,later,terminal,frame,charge,used,rows,off⟩ :=
      ih (src+k) (dst+k+1) z0 p0 (by omega) nextRows goods
    have op0 : z0.fieldOps=s.fieldOps := op
    have room0 : z0.fieldSpace≤max s.fieldSpace (src+k+ps.length*k) := by
      change max u.fieldSpace (dst+k+1) ≤ _
      change u.fieldSpace ≤ max s.fieldSpace (max (src+k) (dst+k)) at room
      omega
    refine ⟨_,out,early.trans later,by simpa only [stopEq,outEq] using terminal,
      rframe.trans frame,charge.trans op0,?_,?_,?_⟩
    · rw [stopEq];omega
    · intro i hi j hj
      cases i with
      | zero =>
        simp only [Nat.zero_mul,Nat.add_zero,List.getElem_cons_zero]
        rw [off _ (.inl (by omega))]
        change Function.update u.fields (dst+k) (1:F) (dst+j)=p.coeff j
        by_cases top : j=k
        · subst j;rw [Function.update_self,←hm.2,coeff_natDegree];exact hm.1.symm
        · rw [Function.update_of_ne (by omega),polygon j (by omega)];exact row _ (by omega)
      | succ i =>
        have eq : dst+(i+1)*(k+1)+j=(dst+k+1)+i*(k+1)+j := by rw [Nat.succ_mul];omega
        rw [eq];exact rows i (by simpa using hi) j hj
    · intro j hj
      rw [outEq] at hj
      exact (off _ (by omega)).trans (beyond _ (by omega))

end ANTLocal.Ch20.CompactFactor
end
