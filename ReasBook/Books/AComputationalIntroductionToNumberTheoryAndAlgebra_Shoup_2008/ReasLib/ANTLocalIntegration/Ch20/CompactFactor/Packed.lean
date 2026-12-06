/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.NaturalCode
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Agenda
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CompactFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine

def extent {F : Type*} [Field F] (ps : List F[X]) : ℕ := (ps.map natDegree).sum

abbrev tagAddress (cell : ℕ) := 20000+cell

/-- A monic factor omits its leading one. The next record therefore begins
exactly one degree later. Lengths reside on the natural tape. -/
def Records {F : Type*} [Field F] (s : State F) : ℕ → List F[X] → Prop
  | _, [] => True
  | i, p::ps => s.naturals (tagAddress i)=p.natDegree ∧
      (∀ j < p.natDegree,s.fields (i+j)=p.coeff j) ∧ Records s (i+p.natDegree) ps

theorem records_append {F : Type*} [Field F] (s : State F) (ps qs : List F[X]) (i : ℕ) :
    Records s i (ps++qs) ↔ Records s i ps ∧ Records s (i+extent ps) qs := by
  induction ps generalizing i with
  | nil => simp [Records,extent]
  | cons p ps ih =>
    simp only [List.cons_append,Records,ih,extent,List.map_cons,List.sum_cons,Nat.add_assoc,
      and_assoc]

theorem records_frame {F : Type*} [Field F] (s t : State F) (ps : List F[X]) (i : ℕ)
    (old : Records s i ps) (positive : ∀ p∈ps, 0 < p.natDegree)
    (field : ∀ j, i ≤ j → j < i+extent ps → t.fields j=s.fields j)
    (header : ∀ j, i ≤ j → j < i+extent ps → t.naturals (tagAddress j)=s.naturals (tagAddress j)) :
    Records t i ps := by
  induction ps generalizing i with
  | nil => trivial
  | cons p ps ih =>
    rcases old with ⟨tag,row,tail⟩
    have eqn : extent (p::ps)=p.natDegree+extent ps := rfl
    rw [eqn] at field header
    have hp := positive p (by simp)
    exact ⟨(header _ (le_refl _) (by omega)).trans tag,
      fun j hj => (field _ (by omega) (by omega)).trans (row j hj),
      ih _ tail (fun q hq => positive q (by simp [hq]))
        (fun j h l => field j (by omega) (by omega))
        (fun j h l => header j (by omega) (by omega))⟩

theorem split_front {F : Type*} [Field F] {f p a b : F[X]} {d : ℕ} {old rest : List F[X]}
    (h : FactorAgenda f d old (p::rest)) (id : a*b=p)
    (ha : a.Monic ∧ 0 < a.natDegree) (hb : b.Monic ∧ 0 < b.natDegree) :
    FactorAgenda f d old (a::b::rest) := by
  refine ⟨?_,?_,h.leaves⟩
  · simpa only [List.prod_append,List.prod_cons,←mul_assoc,id] using
      (show old.prod*((a*b)*rest.prod)=f by rw [id];simpa [List.prod_append] using h.product)
  · intro q hq
    rcases List.mem_append.mp hq with l|r
    · exact h.positive q (List.mem_append_left _ l)
    · rcases List.mem_cons.mp r with rfl|r
      · exact ha
      · rcases List.mem_cons.mp r with rfl|r
        · exact hb
        · exact h.positive q (List.mem_append_right _ (List.mem_cons_of_mem _ r))

abbrev leftAdr := 420
abbrev rightAdr := 421
abbrev slotAdr := 422
abbrev leftLen := 423
abbrev rightLen := 424
abbrev indexReg := 426

def loadLeft : List NatCommand :=
  [.copy moveSrc leftAdr,.copy moveDst slotAdr,.copy moveCount leftLen]
def loadRight : List NatCommand := [.copy moveSrc rightAdr,.copy moveCount rightLen]
def saveWidths : List NatCommand :=
  [.constant indexReg 20000,.add indexReg indexReg slotAdr,.store indexReg leftLen,
   .add indexReg indexReg leftLen,.store indexReg rightLen]
def splitCode (e : ℕ) : Program := controlCode loadLeft ++ (deterministic (moveCode (e+3)) ++
   (controlCode loadRight ++ (deterministic (moveCode (e+11)) ++ controlCode saveWidths)))

structure SplitPorts {F : Type*} (s : State F) (e A B target left right : ℕ) : Prop where
  pc : s.pc=e
  live : s.status=.running
  first : s.naturals leftAdr=A
  second : s.naturals rightAdr=B
  targetAt : s.naturals slotAdr=target
  ld : s.naturals leftLen=left
  rd : s.naturals rightLen=right
  zero : s.naturals ctlZero=0
  one : s.naturals ctlOne=1

/-- Replace one prime-candidate record by two proper factors. All field writes
are confined to its old degree-sized segment. No per-factor stride is paid. -/
theorem split_run {F : Type*} [Field F] (P : Program) (s : State F) (e A B target : ℕ)
    (a b : F[X]) (loc : Placed P e (splitCode e))
    (port : SplitPorts s e A B target a.natDegree b.natDegree)
    (leftPos : 0 < a.natDegree) (aBefore : A+a.natDegree ≤ target)
    (bBefore : B+b.natDegree ≤ target)
    (asrc : ∀ j < a.natDegree,s.fields (A+j)=a.coeff j)
    (bsrc : ∀ j < b.natDegree,s.fields (B+j)=b.coeff j) :
    ∃ ticks z, DetPath P s z ticks ∧ z.pc=e+22 ∧ z.status=.running ∧
      Records z target [a,b] ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace (target+a.natDegree+b.natDegree) ∧
      (∀ j,j < target ∨ target+a.natDegree+b.natDegree ≤ j → z.fields j=s.fields j) ∧
      ∀ i, i≠moveSrc → i≠moveDst → i≠moveCount → i≠indexReg →
        i≠tagAddress target → i≠tagAddress (target+a.natDegree) → z.naturals i=s.naturals i := by
  obtain ⟨cl,rest⟩ := placed_append loc
  obtain ⟨ml,rest⟩ := placed_append rest
  obtain ⟨cr,rest⟩ := placed_append rest
  obtain ⟨mr,cs⟩ := placed_append rest
  let l := controlState loadLeft s
  have lc := control_run P e loadLeft s cl port.pc port.live
  have li : MoveAt l (e+3) A target a.natDegree := by
    refine ⟨?_,port.live,?_,?_,?_,?_,?_⟩ <;>
      simp [l,loadLeft,NatCommand.copy,controlState,NatCommand.apply,NatCommand.effect,
        port.pc,port.first,port.targetAt,port.ld,port.zero,port.one,ctlZero,ctlOne,moveSrc,moveDst,moveCount]
  obtain ⟨t,ltw,mt,lfr,lf,ls,lrow,loff⟩ := move_run P (e+3) A target a.natDegree l ml li (.inl aBefore)
  let r := controlState loadRight t
  have tp : t.pc=e+9 := mt.pc
  have rc := control_run P (e+9) loadRight t cr tp mt.running
  have rt (i : ℕ) (x : i≠moveSrc) (y : i≠moveDst) (k : i≠moveCount) : t.naturals i=s.naturals i := by
    rw [lfr i x y k]
    simp [l,loadLeft,NatCommand.copy,controlState,NatCommand.apply,NatCommand.effect,
      Function.update_of_ne,x,y,k]
  have ri : MoveAt r (e+11) B (target+a.natDegree) b.natDegree := by
    have sec := (rt rightAdr (by decide) (by decide) (by decide)).trans port.second
    have size := (rt rightLen (by decide) (by decide) (by decide)).trans port.rd
    refine ⟨?_,mt.running,?_,?_,?_,?_,?_⟩ <;>
      simp [r,loadRight,NatCommand.copy,controlState,NatCommand.apply,NatCommand.effect,
        tp,sec,size,mt.zero,mt.one,mt.dst,ctlZero,ctlOne,moveSrc,moveDst,moveCount]
  obtain ⟨u,rtw,mu,rfr,rf,rs,rrow,roff⟩ := move_run P (e+11) B (target+a.natDegree)
    b.natDegree r mr ri (.inl (by omega))
  let z := controlState saveWidths u
  have up : u.pc=e+17 := mu.pc
  have sc := control_run P (e+17) saveWidths u cs up mu.running
  have ut (i : ℕ) (x : i≠moveSrc) (y : i≠moveDst) (k : i≠moveCount) : u.naturals i=s.naturals i := by
    rw [rfr i x y k]
    change (controlState loadRight t).naturals i=_
    simp [loadRight,NatCommand.copy,controlState,NatCommand.apply,NatCommand.effect,
      Function.update_of_ne,x,k,rt i x y k]
  have addr := (ut slotAdr (by decide) (by decide) (by decide)).trans port.targetAt
  have la := (ut leftLen (by decide) (by decide) (by decide)).trans port.ld
  have lb := (ut rightLen (by decide) (by decide) (by decide)).trans port.rd
  have indexA : tagAddress target≠indexReg := by simp [tagAddress,indexReg];omega
  have indexB : tagAddress (target+a.natDegree)≠indexReg := by simp [tagAddress,indexReg];omega
  have indexL : tagAddress target≠leftLen := by simp [tagAddress,leftLen];omega
  have indexR : tagAddress target≠rightLen := by simp [tagAddress,rightLen];omega
  have diff : tagAddress target≠tagAddress (target+a.natDegree) := by simp [tagAddress];omega
  have finalNat : z.naturals = Function.update (Function.update
    (Function.update u.naturals indexReg (tagAddress (target+a.natDegree)))
      (tagAddress target) a.natDegree) (tagAddress (target+a.natDegree)) b.natDegree := by
    funext i
    simp only [z,saveWidths,controlState,List.foldl_cons,List.foldl_nil,NatCommand.apply,NatCommand.effect]
    simp only [slotAdr,indexReg,leftLen,rightLen,Function.update_self] at addr la lb ⊢
    have t0 : (426:ℕ) ≠ 20000+target := by omega
    have t1 : (423:ℕ) ≠ 20000+target := by omega
    have t2 : (424:ℕ) ≠ 20000+target := by omega
    simp [addr,la,lb,Function.update_of_ne,t0,t1,t2,tagAddress,add_assoc]
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega
  refine ⟨_,z,lc.trans (ltw.trans (rc.trans (rtw.trans sc))),?_,mu.running,?_,rf.trans lf,?_,?_,?_⟩
  · simp [z,saveWidths,controlState,NatCommand.apply,up]
  · refine ⟨?_,?_,?_,?_,trivial⟩
    · rw [finalNat,Function.update_of_ne diff,Function.update_self]
    · intro j hj
      change u.fields _=_
      rw [roff _ (.inl (by omega)),show r.fields (target+j)=t.fields (target+j) from rfl,lrow j hj]
      exact asrc j hj
    · rw [finalNat,Function.update_self]
    · intro j hj
      change u.fields _=_
      rw [rrow j hj,show r.fields (B+j)=t.fields (B+j) from rfl,loff _ (.inl (by omega))]
      exact bsrc j hj
  · change u.fieldSpace ≤ _
    change t.fieldSpace ≤ max s.fieldSpace (max (A+a.natDegree) (target+a.natDegree)) at ls
    change u.fieldSpace ≤ max t.fieldSpace (max (B+b.natDegree) (target+a.natDegree+b.natDegree)) at rs
    omega
  · intro j hj
    change u.fields j=_
    rw [roff _ (by omega),show r.fields j=t.fields j from rfl,loff _ (by omega)]
    rfl
  · intro i x y k ix il ir
    rw [finalNat,Function.update_of_ne ir,Function.update_of_ne il,Function.update_of_ne ix]
    exact ut i x y k

end ANTLocal.Ch20.CompactFactor
end
