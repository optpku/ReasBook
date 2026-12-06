/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.Transport
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.SplitDrift
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CompactFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch19 EDFMachine Berlekamp.B2Machine EqualDegreeOutput
variable {F : Type*} [Field F] [Fintype F]

def newTodo (g a b : F[X]) (tail : List F[X]) : List F[X] :=
  if 0 < a.natDegree ∧ 0 < b.natDegree then a::b::tail else g::tail

omit [Fintype F] in
theorem newTodo_potential [DecidableEq F] (g v : F[X]) (tail : List F[X]) :
    potential (newTodo g (monicGCD v g) (g/monicGCD v g) tail)=potential (splitTodo g v tail) := by
  unfold newTodo splitTodo
  dsimp only
  split <;> simp [potential,List.map_append,List.sum_append] <;> try omega

/-- On a trivial split the two guard branches jump directly to the dispatcher.
A proper divisor triggers both dense copies and the in-place metadata update. -/
theorem next_agenda_at (P : Program) (sites : AgendaSites P) (extra : ℕ) (f g a b : F[X]) (k : ℕ) (done tail : List F[X]) (s : State F)
    (h : Active f k s done (g::tail) splitPC extra)
    (cw : s.naturals currentWidthReg=g.natDegree+1) (left : s.naturals 8=a.natDegree)
    (hm : a.Monic) (hn : b.Monic) (prod : a*b=g)
    (first : ∀ i < a.natDegree, s.fields i=a.coeff i)
    (second : ∀ i < b.natDegree, s.fields (10*g.natDegree+2+(a.natDegree+i))=b.coeff i) :
    ∃ ticks z, DetPath P s z ticks ∧ Active f k z done (newTodo g a b tail) headPC extra ∧ z.fieldOps=s.fieldOps := by
  let R := B f+extent done
  let d := g.natDegree
  have deg : a.natDegree+b.natDegree=d := by rw [←natDegree_mul hm.ne_zero hn.ne_zero,prod]
  have fits := h.agenda.width (p:=g) (by simp)
  have total : extent done+d+extent tail=f.natDegree := by simpa [extent,d,Nat.add_assoc] using h.agenda.totalDegree
  obtain ⟨sel,rest⟩ := placed_append sites.split
  obtain ⟨setup,rest⟩ := placed_append rest
  obtain ⟨commit,jump⟩ := placed_append rest
  have addr0 : P[splitPC]?=some (det (.natSub oldDegree currentWidthReg ctlOne)) := sel 0 (by decide)
  have addr1 : P[453]?=some (det (.branchNatEq 8 ctlZero headPC 454)) := sel 1 (by decide)
  have addr2 : P[454]?=some (det (.branchNatEq 8 oldDegree headPC 455)) := sel 2 (by decide)
  let t := FieldRAM.nextNat s oldDegree d
  have compute : DetPath P s t 1 := by
    apply DetPath.one (h.pc.symm ▸ addr0)
    simp [t,FieldRAM.step,h.pc,h.live,cw,h.controls.one,det_fetch addr0,d]
  have r0 : t.naturals 8=a.natDegree := by simpa [t,FieldRAM.nextNat] using left
  have z0 : t.naturals ctlZero=0 := by simpa [t,FieldRAM.nextNat] using h.controls.zero
  have rd : t.naturals oldDegree=d := by simp [t,FieldRAM.nextNat]
  have step1 := eq_branch_run P t addr1 (by simp [t,FieldRAM.nextNat,h.pc]) h.live
  let u := {t with pc:=454}
  have step2 := eq_branch_run P u addr2 rfl h.live
  have trivial (z : State F) (ticks : ℕ) (path : DetPath P s z ticks) (pc : z.pc=headPC)
      (live : z.status=.running) (nats : z.naturals=t.naturals) (fs : z.fields=s.fields)
      (space : z.fieldSpace=s.fieldSpace) (ops : z.fieldOps=s.fieldOps)
      (no : ¬(0<a.natDegree ∧ 0<b.natDegree)) :
      ∃ ticks z, DetPath P s z ticks ∧ Active f k z done (newTodo g a b tail) headPC extra ∧ z.fieldOps=s.fieldOps := by
    rw [newTodo,if_neg no]
    refine ⟨ticks,z,path,transport h pc live ?_ ?_ (fun i _ => congrFun fs i) (finite_after path h.memory) (space.trans_le h.space),ops⟩
    · intro i hi
      have ne : i≠oldDegree := by
        simp only [protectedRegs,List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      rw [nats];exact Function.update_of_ne ne _ _
    · intro i
      rw [nats]
      exact Function.update_of_ne (by dsimp [tagAddress,oldDegree];omega) _ _
  by_cases zero : a.natDegree=0
  · rw [if_pos (r0.trans (zero.trans z0.symm))] at step1
    exact trivial _ _ (compute.trans step1) rfl h.live rfl rfl rfl rfl (by omega)
  rw [if_neg (by rw [r0,z0];exact zero)] at step1
  have ur : u.naturals 8=a.natDegree := r0
  have ud : u.naturals oldDegree=d := rd
  by_cases all : a.natDegree=d
  · rw [if_pos (ur.trans (all.trans ud.symm))] at step2
    exact trivial _ _ (compute.trans (step1.trans step2)) rfl h.live rfl rfl rfl rfl (by omega)
  rw [if_neg (by rw [ur,ud];exact all)] at step2
  let v := {u with pc:=455}
  let m := controlState findInputs v
  have launch := control_run P 455 findInputs v setup rfl h.live
  have before := compute.trans (step1.trans (step2.trans launch))
  have params : SplitPorts m commitPC 0 (10*d+2+a.natDegree) R a.natDegree b.natDegree := by
    have eight : v.naturals 8=a.natDegree := r0
    have totalD : v.naturals oldDegree=d := rd
    have z : v.naturals ctlZero=0 := z0
    have o : v.naturals ctlOne=1 := by simpa [v,u,t,FieldRAM.nextNat] using h.controls.one
    have cursor : v.naturals slotAdr=R := by simpa [v,u,t,FieldRAM.nextNat,R] using h.cursor
    refine ⟨rfl,h.live,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [m,findInputs,controlState,NatCommand.copy,
      NatCommand.apply,NatCommand.effect,eight,totalD,z,o,cursor,show d-a.natDegree=b.natDegree by omega]
  have frm (i : ℕ) (ci : i≠oldDegree) (ca : i≠leftAdr) (cb : i≠rightAdr) (cd : i≠leftLen)
      (ce : i≠rightLen) (cf : i≠indexReg) : m.naturals i=s.naturals i := by
    simp [m,v,u,t,findInputs,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,
      FieldRAM.nextNat,Function.update_of_ne,ci,ca,cb,cd,ce,cf]
  have regs : ∀ i∈protectedRegs,m.naturals i=s.naturals i := by
    intro i hi
    simp only [protectedRegs,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      apply frm <;> decide
  have tab : Records m (B f) (done++g::tail) :=
    records_frame _ _ _ _ h.pool (fun g hg => (h.agenda.positive g hg).2) (fun _ _ _ => rfl)
      (fun i _ _ => by apply frm <;> dsimp [tagAddress,oldDegree,leftAdr,rightAdr,leftLen,rightLen,indexReg] <;> omega)
  have apos : 0<a.natDegree := by omega
  have bpos : 0<b.natDegree := by omega
  have fieldsM : m.fields=s.fields := rfl
  obtain ⟨n,z,wrote,atZ,live,mem,agenda,ops,room,fields,nat⟩ :=
    commit_run P m commitPC 0 (10*d+2+a.natDegree) (B f) k f g a b done tail commit h.agenda tab params prod
       ⟨hm,apos⟩ ⟨hn,bpos⟩ (by dsimp [B,poolStart,d] at *;omega) (by dsimp [B,poolStart,d] at *;omega)
       (fun i hi => by rw [fieldsM,Nat.zero_add];exact first i hi)
       (fun i hi => by rw [fieldsM];simpa [d,Nat.add_assoc] using second i hi)
  have last : P[485]?=some (det (.jump headPC)) := jump 0 (by simp)
  have ret := jump_run P z last atZ live
  let result := {z with pc:=headPC}
  have path := before.trans (wrote.trans ret)
  have preserve (i : ℕ) (hi : i∈protectedRegs) : result.naturals i=s.naturals i := by
    rw [←regs i hi]
    apply nat
    all_goals simp only [protectedRegs,List.mem_cons,List.not_mem_nil,or_false] at hi
              rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rw [newTodo,if_pos ⟨apos,bpos⟩]
  refine ⟨_,result,path,⟨rfl,live,?_,(preserve _ (by decide)).trans h.cursor,
    (preserve _ (by decide)).trans h.limit,(preserve _ (by decide)).trans h.count,
    (preserve _ (by decide)).trans h.width,agenda,?_,?_,finite_after path h.memory,?_⟩,ops⟩
  · apply h.controls.transport;intro i hi;apply preserve;exact List.mem_append_left _ hi
  · exact records_frame z result _ _ mem (fun g hg => (agenda.positive g hg).2)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  · intro j lo hi
    exact (fields _ (.inl (by dsimp [B,poolStart];omega))).trans (h.zeroGap j lo hi)
  · exact room.trans (max_le h.space (Nat.le_add_right _ _))

theorem next_agenda (odd : Bool) (f g a b : F[X]) (k : ℕ) (done tail : List F[X]) (s : State F)
    (h : Active f k s done (g::tail) splitPC)
    (cw : s.naturals currentWidthReg=g.natDegree+1) (left : s.naturals 8=a.natDegree)
    (hm : a.Monic) (hn : b.Monic) (prod : a*b=g)
    (first : ∀ i < a.natDegree, s.fields i=a.coeff i)
    (second : ∀ i < b.natDegree, s.fields (10*g.natDegree+2+(a.natDegree+i))=b.coeff i) :
    ∃ ticks z, DetPath (tape odd) s z ticks ∧ Active f k z done (newTodo g a b tail) ∧ z.fieldOps=s.fieldOps :=
  next_agenda_at (tape odd) (sites odd).agenda 0 f g a b k done tail s h cw left hm hn prod first second

end ANTLocal.Ch20.CompactFactor
end
