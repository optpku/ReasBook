/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RadicalProduct
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Control
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_6_1
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.Berlekamp ANTLocal.Ch20.Berlekamp.B1Machine ANTLocal.Ch20.Berlekamp.B2Machine

abbrev powerSlot := 710
abbrev powerLeft := 711
def powerPorts : List NatCommand := [.copy moveSrc 18,.copy moveDst powerSlot,.copy moveCount 17]
def powerNext : List NatCommand := [.add powerSlot powerSlot 17,.sub powerLeft powerLeft ctlOne]
def babyCode (e : ℕ) : Program :=
  [det (.branchNatEq powerLeft ctlZero (e+81) (e+1))] ++ (controlCode powerPorts ++
    (deterministic (moveCode (e+4)) ++ (deterministic (rowMultiplyCode (e+10)) ++
      (controlCode powerNext ++ [det (.jump e)]))))

structure BabyAt {F : Type*} [Field F] (s : State F) (e slot n : ℕ) (f a x : F[X]) : Prop where
  pc : s.pc=e
  go : s.status=.running
  cfg : RowControls s f.natDegree
  ptr : s.naturals powerSlot=slot
  left : s.naturals powerLeft=n
  zero : s.naturals ctlZero=0
  one : s.naturals ctlOne=1
  val : ∀ j < f.natDegree,s.fields (3*f.natDegree+1+j)=x.coeff j
  gen : ∀ j < f.natDegree,s.fields (f.natDegree+1+j)=a.coeff j
  mod_ : ∀ j < f.natDegree,s.fields j=f.coeff j
  free : ∀ j < 2*f.natDegree,s.fields (6*f.natDegree+1+j)=0

/-- Emit one length-d baby power and multiply the accumulator by the generator.
The table may live immediately adjacent to the linear arithmetic scratch. -/
theorem baby_one {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F) (t e slot n : ℕ)
    (f a x : F[X]) (hm : f.Monic) (pos : 0<f.natDegree) (aSmall : a.natDegree<f.natDegree)
    (xSmall : x.natDegree<f.natDegree) (high : 9*f.natDegree+3≤slot) (loc : Placed P e (babyCode e))
    (st : BabyAt (FieldRAM.run (RandomFieldRAM.deterministicCode P) I t) e slot (n+1) f a x) :
    let s:=FieldRAM.run (RandomFieldRAM.deterministicCode P) I t
    ∃ ticks,
      let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t + ticks)
      BabyAt z e (slot+f.natDegree) n f a ((x*a)%ₘf) ∧
      (∀ j < f.natDegree,z.fields (slot+j)=x.coeff j) ∧
      (∀ i : ℕ, 9 * f.natDegree + 3 ≤ i → (i < slot ∨ slot + f.natDegree ≤ i) → z.fields i = s.fields i) ∧
      (∀ i : ℕ, 711 < i → z.naturals i = s.naturals i) ∧ z.fieldOps=s.fieldOps+4*f.natDegree*f.natDegree ∧
      z.fieldSpace≤max s.fieldSpace (slot+f.natDegree) := by
  let raw:=RandomFieldRAM.deterministicCode P
  let s:=FieldRAM.run raw I t
  let d:=f.natDegree
  change BabyAt s e slot (n+1) f a x at st
  obtain ⟨gate,tail⟩:=placed_append loc
  obtain ⟨prep,tail⟩:=placed_append tail
  obtain ⟨copy,tail⟩:=placed_append tail
  obtain ⟨multiply,tail⟩:=placed_append tail
  obtain ⟨advance,last⟩:=placed_append tail
  have br := eq_branch_run P s (show P[e]?=some (det (.branchNatEq powerLeft ctlZero (e+81) (e+1))) from
    by simpa using gate 0 (by simp)) st.pc st.go
  rw [if_neg (by rw [st.left,st.zero];omega)] at br
  let sa : State F:={s with pc:=e+1}
  let u:=controlState powerPorts sa
  have pu : DetPath P sa u 3 := control_run P (e+1) powerPorts sa prep rfl st.go
  have m : MoveAt u (e+4) (3*d+1) slot d := by
    constructor <;> simp [u,sa,powerPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,
      st.cfg.accumulator,st.cfg.width,st.ptr,st.zero,st.one,st.go,d]
  have apart : 3*d+1+d≤slot ∨ slot+d≤3*d+1 := .inl (by dsimp [d];omega)
  obtain ⟨v,moved,mv,frame,zero,space,rows,kept⟩:=move_run P (e+4) (3*d+1) slot d u copy m apart
  let t1:=t+(1+(3+(6*d+1)))
  have eq : FieldRAM.run raw I t1=v := RadicalProduct.advance_path I (br.trans (pu.trans moved)) rfl
  have vn(i)(a:i≠moveSrc)(b:i≠moveDst)(c:i≠moveCount) : v.naturals i=s.naturals i := by
    rw [frame i a b c]
    simp [u,sa,powerPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,Function.update_of_ne,a,b,c]
  have cfg : RowControls v d :=
    ⟨(vn _ (by decide) (by decide) (by decide)).trans st.cfg.width,
     (vn _ (by decide) (by decide) (by decide)).trans st.cfg.accumulator,
     (vn _ (by decide) (by decide) (by decide)).trans st.cfg.work,
     (vn _ (by decide) (by decide) (by decide)).trans st.cfg.scratch,
     (vn _ (by decide) (by decide) (by decide)).trans st.cfg.generator,
     (vn _ (by decide) (by decide) (by decide)).trans st.cfg.product⟩
  have low (j : ℕ)(h:j<slot) : v.fields j=s.fields j := kept j (.inl h)
  have get (j)(hj:j<68) : raw[(e+10)+j]?=(rowMultiplyCode (e+10))[j]? := by
    have bound:j<(rowMultiplyCode (e+10)).length:=by rwa [rowMultiplyCode_length]
    rw [List.getElem?_eq_getElem bound]
    exact det_fetch (placed_det multiply (List.getElem?_eq_getElem bound))
  have high' : 9*d+3≤slot:=high
  obtain ⟨pc2,go2,cost2,sp2,preserve,data,cleared,kf⟩:=rowMultiply_correct raw I t1 (e+10) d f a x get
    (eq ▸ mv.pc) (eq ▸ mv.running) (eq ▸ cfg) hm rfl pos aSmall xSmall
    (fun j hj=>eq ▸ (low _ (by omega)).trans (st.val j hj))
    (fun j hj=>eq ▸ (low _ (by omega)).trans (st.gen j hj))
    (fun j hj=>eq ▸ (low _ (by omega)).trans (st.mod_ j hj))
    (fun j hj=>eq ▸ (low _ (by omega)).trans (st.free j hj))
  let t2:=t1+rowMultiplyFuel d
  let y:=FieldRAM.run raw I t2
  let w:=controlState powerNext y
  change y.pc = (e+10)+68 at pc2
  have atY : y.pc=e+78:=by omega
  have ad : DetPath P y w 2:=control_run P (e+78) powerNext y advance atY go2
  have wp : w.pc=e+80:=by simp [w,powerNext,controlState,NatCommand.apply,atY,Nat.add_assoc]
  have step := jump_run P w (show P[e+80]?=some (det (.jump e)) from last 0 (by simp)) wp go2
  let z : State F:={w with pc:=e}
  have ez:FieldRAM.run raw I (t2+(2+1))=z:=RadicalProduct.advance_path I (ad.trans step) rfl
  have ny (j)(large:14≤j)(a:j≠moveSrc)(b:j≠moveDst)(c:j≠moveCount) : y.naturals j=s.naturals j := by
    have pr:=preserve j large;rw [eq] at pr;exact pr.trans (vn j a b c)
  have keepFar (j)(h:9*d+3≤j) : y.fields j=v.fields j := by
    simpa only [eq] using kf j (.inr (by omega)) (.inr (by omega)) (by omega) (by omega)
  have byMod (j)(h:j<3*d+1) : y.fields j=v.fields j := by
    simpa only [eq] using kf j (.inl h) (.inl (by omega)) (by omega) (by omega)
  let ticks:=1+(3+(6*d+1))+rowMultiplyFuel d+(2+1)
  have clock:t+ticks=t2+(2+1):=by dsimp only [ticks,t2,t1];omega
  refine ⟨ticks,?_⟩
  change BabyAt (FieldRAM.run raw I (t+ticks)) _ _ _ _ _ _ ∧ _
  rw [clock,ez]
  have zr (j)(hi:14≤j)(a:j≠moveSrc)(b:j≠moveDst)(c:j≠moveCount)(p:j≠powerSlot)(l:j≠powerLeft) :
      z.naturals j=s.naturals j := by
    simp [z,w,powerNext,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,p,l,ny j hi a b c]
  have nslot: y.naturals powerSlot=slot := (ny _ (by decide) (by decide) (by decide) (by decide)).trans st.ptr
  have nleft: y.naturals powerLeft=n+1 := (ny _ (by decide) (by decide) (by decide) (by decide)).trans st.left
  have n17:y.naturals 17=d := (ny _ (by decide) (by decide) (by decide) (by decide)).trans st.cfg.width
  have nOne:y.naturals ctlOne=1 := (ny _ (by decide) (by decide) (by decide) (by decide)).trans st.one
  have zcfg : RowControls z d := by
    constructor <;> rw [zr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    all_goals first | exact st.cfg.width | exact st.cfg.accumulator | exact st.cfg.work |
      exact st.cfg.scratch | exact st.cfg.generator | exact st.cfg.product
  refine ⟨⟨rfl,go2,zcfg,?_,?_,?_,?_,data,?_,?_,cleared⟩,?_,?_,?_,?_,?_⟩
  · simp [z,w,powerNext,controlState,NatCommand.apply,NatCommand.effect,nslot,n17,d]
  · simp [z,w,powerNext,controlState,NatCommand.apply,NatCommand.effect,nleft,nOne]
  · exact (zr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans st.zero
  · exact (zr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans st.one
  · intro j hj;exact (byMod _ (by dsimp [d];omega)).trans ((low _ (by omega)).trans (st.gen j hj))
  · intro j hj;exact (byMod _ (by dsimp [d];omega)).trans ((low _ (by omega)).trans (st.mod_ j hj))
  · intro j hj;exact (keepFar _ (by omega)).trans ((rows j hj).trans (st.val j hj))
  · intro j h o;exact (keepFar j h).trans (kept j o)
  · intro j h;apply zr <;> unfold moveSrc moveDst moveCount powerSlot powerLeft at * <;> omega
  · change y.fieldOps=s.fieldOps+4*d*d
    rw [eq] at cost2
    exact cost2.trans (by rw [zero];rfl)
  · change y.fieldSpace≤max s.fieldSpace (slot+d)
    rw [eq] at sp2
    change v.fieldSpace≤max s.fieldSpace (max (3*d+1+d) (slot+d)) at space
    exact sp2.trans (by omega)
end ANTLocal.Ch20.FastFactor
end
