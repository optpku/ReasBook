/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BasisInput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Control
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine

def stageBasis : List NatCommand := [.constant moveSrc 0,.add moveDst 381 382,.copy moveCount 383]
def restoreInput : List NatCommand := [.copy moveSrc 381,.constant moveDst 0,.add moveCount 382 383]
def fieldTransfer (e : ℕ) : Program :=
  controlCode stageBasis ++ (deterministic (moveCode (e+3)) ++
    (controlCode restoreInput ++ deterministic (moveCode (e+12))))

/-- The running B1 machine has returned the basis coefficients at cell zero,
and the original polynomial has been preserved at a disjoint address A.
The two actual field copies produce exactly the dense B2 input. -/
theorem fieldTransfer_run {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (P : Program) (e A : ℕ) (f : F[X]) (g : Fin r → F[X]) (s : State F)
    (loc : Placed P e (fieldTransfer e)) (pc : s.pc=e) (alive : s.status=.running)
    (archive : s.naturals 381=A) (width : s.naturals 382=f.natDegree+1)
    (len : s.naturals 383=(basisFields g).length)
    (zero : s.naturals ctlZero=0) (one : s.naturals ctlOne=1)
    (apart : f.natDegree+1+(basisFields g).length ≤ A)
    (original : ∀ i (hi : i<f.natDegree+1), s.fields (A+i)=f.coeff i)
    (basis : ∀ i (hi : i<(basisFields g).length), s.fields i=(basisFields g)[i]) :
    ∃ t z, DetPath P s z t ∧ z.pc=e+18 ∧ z.status=.running ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (A+f.natDegree+1+(basisFields g).length) ∧
      (∀ i (hi : i<(b2Input f g).fields.length), z.fields i=(b2Input f g).fields[i]) ∧
      moveFrame s z := by
  let W := f.natDegree+1
  let L := (basisFields g).length
  obtain ⟨pre,rest⟩ := placed_append loc
  obtain ⟨copy,rest⟩ := placed_append rest
  obtain ⟨post,load⟩ := placed_append rest
  let a := controlState stageBasis s
  have first : DetPath P s a 3 := control_run P e _ s pre pc alive
  have aStart : MoveAt a (e+3) 0 (A+W) L := by
    refine ⟨?_,alive,?_,?_,?_,?_,?_⟩ <;> simp [a,controlState,stageBasis,NatCommand.apply,
      NatCommand.copy,NatCommand.effect,pc,archive,width,len,zero,one,L,W,Nat.add_assoc]
  have separation : 0+L ≤ A+W := by change W+L ≤ A at apart;omega
  obtain ⟨m,stage,stageEnd,frame,spent,space,stored,stable⟩ :=
    move_run P (e+3) 0 (A+W) L a copy aStart (.inl separation)
  have old (i : ℕ) (x : i≠moveSrc) (y : i≠moveDst) (w : i≠moveCount) :
      a.naturals i=s.naturals i := by
    simp [a,controlState,stageBasis,NatCommand.apply,NatCommand.copy,NatCommand.effect,x,y,w]
  have keep := fun i x y w => (frame i x y w).trans (old i x y w)
  have ma := (keep 381 (by decide) (by decide) (by decide)).trans archive
  have mw := (keep 382 (by decide) (by decide) (by decide)).trans width
  have ml := (keep 383 (by decide) (by decide) (by decide)).trans len
  let b := controlState restoreInput m
  have second : DetPath P m b 3 := control_run P (e+9) _ m post (by simpa [Nat.add_assoc] using stageEnd.pc) stageEnd.running
  have bStart : MoveAt b (e+12) A 0 (W+L) := by
    refine ⟨?_,stageEnd.running,?_,?_,?_,?_,?_⟩ <;> simp [b,controlState,restoreInput,NatCommand.apply,
      NatCommand.copy,NatCommand.effect,stageEnd.pc,ma,mw,ml,stageEnd.zero,stageEnd.one,W,L,Nat.add_assoc]
  obtain ⟨z,loadAll,final,frame',spent',space',restored,_⟩ :=
    move_run P (e+12) A 0 (W+L) b load bStart (.inr (by simpa using apart))
  refine ⟨_,z,first.trans (stage.trans (second.trans loadAll)),by simpa [Nat.add_assoc] using final.pc,
    final.running,spent'.trans spent,?_,?_,?_⟩
  · change z.fieldSpace ≤ max s.fieldSpace (A+f.natDegree+1+L)
    change m.fieldSpace ≤ max s.fieldSpace (max (0+L) (A+W+L)) at space
    change z.fieldSpace ≤ max m.fieldSpace (max (A+(W+L)) (0+(W+L))) at space'
    dsimp only [W] at *
    omega
  · intro i hi
    have concat : (b2Input f g).fields=polynomialCoefficients f++basisFields g := rfl
    have wlen : (polynomialCoefficients f).length=W := by simp [W,polynomialCoefficients]
    have inside : i<W+L := by simpa only [concat,List.length_append,wlen,L] using hi
    have read := restored i inside
    change z.fields (0+i)=m.fields (A+i) at read
    rw [Nat.zero_add] at read
    rw [read]
    change m.fields (A+i)=(polynomialCoefficients f++basisFields g)[i]
    by_cases early : i<W
    · rw [List.getElem_append_left (wlen.symm ▸ early)]
      have stayed := stable (A+i) (.inl (by omega))
      change m.fields (A+i)=s.fields (A+i) at stayed
      rw [stayed,original i early]
      simp only [polynomialCoefficients,List.getElem_ofFn]
    · let j := i-W
      have jlt : j<L := by dsimp [j];omega
      have ji : A+W+j=A+i := by dsimp [j];omega
      have got := stored j jlt
      change m.fields (A+W+j)=s.fields (0+j) at got
      rw [ji,Nat.zero_add,basis j jlt] at got
      rw [List.getElem_append_right (by omega)]
      exact got.trans (getElem_congr_idx (by dsimp only [j];rw [wlen]))
  · intro i x y w
    rw [frame' i x y w]
    change (controlState restoreInput m).naturals i=s.naturals i
    simpa [controlState,restoreInput,NatCommand.apply,NatCommand.copy,NatCommand.effect,x,y,w] using keep i x y w

end ANTLocal.Ch20.Berlekamp.Handoff
end
