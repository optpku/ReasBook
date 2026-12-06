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

/-- Same successful write covers the entire live agenda while touching exactly
the space of its former head. Together all records occupy the input degree. -/
theorem commit_run {F : Type*} [Field F] (P : Program) (s : State F) (e A B base k : ℕ)
    (f p a b : F[X]) (done rest : List F[X]) (loc : Placed P e (splitCode e))
    (agenda : FactorAgenda f k done (p::rest)) (old : Records s base (done++p::rest))
    (ports : SplitPorts s e A B (base+extent done) a.natDegree b.natDegree)
    (hprod : a*b=p) (ha : a.Monic ∧ 0 < a.natDegree) (hb : b.Monic ∧ 0 < b.natDegree)
    (beforeA : A+a.natDegree ≤ base+extent done) (beforeB : B+b.natDegree ≤ base+extent done)
    (asrc : ∀ j < a.natDegree,s.fields (A+j)=a.coeff j)
    (bsrc : ∀ j < b.natDegree,s.fields (B+j)=b.coeff j) :
    ∃ ticks z, DetPath P s z ticks ∧ z.pc=e+22 ∧ z.status=.running ∧
      Records z base (done++a::b::rest) ∧ FactorAgenda f k done (a::b::rest) ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (base+f.natDegree) ∧
      (∀ i, i < base ∨ base+f.natDegree ≤ i → z.fields i=s.fields i) ∧
      ∀ i, i < 20000 → i≠moveSrc → i≠moveDst → i≠moveCount → i≠indexReg → z.naturals i=s.naturals i := by
  let target := base+extent done
  have deg : a.natDegree+b.natDegree=p.natDegree := by rw [←hprod,natDegree_mul ha.1.ne_zero hb.1.ne_zero]
  have sum : extent done+p.natDegree+extent rest=f.natDegree := by
    simpa [extent,Nat.add_assoc] using agenda.totalDegree
  obtain ⟨ticks,z,path,pc,live,both,ops,space,off,nat⟩ :=
    split_run P s e A B target a b loc ports ha.2 beforeA beforeB asrc bsrc
  obtain ⟨oldDone,oldCur⟩ := (records_append s _ _ _).mp old
  rcases oldCur with ⟨_,_,oldRest⟩
  have hdr (j : ℕ) (a0 : j≠target) (a1 : j≠target+a.natDegree) :
      z.naturals (tagAddress j)=s.naturals (tagAddress j) := by
    apply nat <;> dsimp [tagAddress,moveSrc,moveDst,moveCount,indexReg] <;> omega
  have doneReady : Records z base done :=
    records_frame _ _ _ _ oldDone (fun g hg => (agenda.positive _ (List.mem_append_left _ hg)).2)
      (fun j _ hj => off _ (.inl hj))
      (fun j _ hj => hdr j (by dsimp [target];omega) (by dsimp [target];omega))
  have restReady : Records z (target+p.natDegree) rest :=
    records_frame _ _ _ _ oldRest (fun g hg => (agenda.positive _ (List.mem_append_right _ (List.mem_cons_of_mem _ hg))).2)
      (fun j hj _ => off _ (.inr (by omega)))
      (fun j hj _ => hdr j (by omega) (by omega))
  refine ⟨ticks,z,path,pc,live,(records_append z _ _ _).mpr ⟨doneReady,?_⟩,
    split_front agenda hprod ha hb,ops,?_,?_,?_⟩
  · obtain ⟨wa,fa,wb,fb,_⟩ := both
    exact ⟨wa,fa,wb,fb,by simpa [target,deg,Nat.add_assoc] using restReady⟩
  · exact space.trans (max_le_max_left _ (by dsimp [target];omega))
  · intro i hi
    apply off
    dsimp [target]
    omega
  · intro i hi x y h ix
    apply nat _ x y h ix <;> dsimp [tagAddress] <;> omega

end ANTLocal.Ch20.CompactFactor
end
