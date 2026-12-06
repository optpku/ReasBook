/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PhaseIsolation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.FiniteMemoryCore
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Shadow
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine

def evenImage {F : Type*} (s : State F) (N : ℕ) : FieldRAM.Input F :=
  ⟨List.ofFn fun i : Fin N => s.naturals (evenCell i),List.ofFn fun i : Fin s.fieldSpace => s.fields (evenCell i)⟩

theorem image_cells {F : Type*} [Field F] (s : State F) (N : ℕ)
    (natZero : ∀ i ≥ N,s.naturals i=0) (fieldZero : ∀ i ≥ s.fieldSpace,s.fields i=0) :
    (∀ i, (FieldRAM.initial (evenImage s N)).naturals i=s.naturals (evenCell i)) ∧
    (∀ i, (FieldRAM.initial (evenImage s N)).fields i=s.fields (evenCell i)) := by
  constructor <;> intro i
  · by_cases hi : i<N
    · simp [evenImage,FieldRAM.initial,List.getElem?_ofFn,hi]
    · simp [evenImage,FieldRAM.initial,List.getElem?_ofFn,hi,natZero (evenCell i) (by dsimp [evenCell];omega)]
  · by_cases hi : i<s.fieldSpace
    · simp [evenImage,FieldRAM.initial,List.getElem?_ofFn,hi]
    · simp [evenImage,FieldRAM.initial,List.getElem?_ofFn,hi,fieldZero (evenCell i) (by dsimp [evenCell];omega)]

private theorem bank_costed {F : Type*} [Field F] (body : FieldRAM.Program) (P : Program)
    (I : FieldRAM.Input F) {entry resume cap charge : ℕ} {kn : ℕ → ℕ} {kf : ℕ → F}
    (t : State F) (loc : Placed P entry (bankCode entry resume body))
    (init : Banked entry resume cap kn kf (withPriorCharge charge (FieldRAM.initial I)) t)
    (fuel : ℕ) (safe : (FieldRAM.run body I fuel).status≠.fault) :
    ∃ n u, DetPath P t u n ∧
      Banked entry resume cap kn kf (withPriorCharge charge (FieldRAM.run body I fuel)) u := by
  induction fuel with
  | zero => exact ⟨0,t,.nil _,init⟩
  | succ j ih =>
    let a := FieldRAM.run body I j
    change (FieldRAM.step body a).status≠.fault at safe
    have clean : a.status≠.fault := by
      intro bad
      simp [FieldRAM.step,bad] at safe
    obtain ⟨ticks,u,ran,corr⟩ := ih clean
    change Banked entry resume cap kn kf (withPriorCharge charge a) u at corr
    by_cases go : a.status=.running
    · have cs : (FieldRAM.step body (withPriorCharge charge a)).status≠.fault := by
        rw [step_prior_charge];exact safe
      obtain ⟨z,next,stop⟩ := bank_step body P loc corr go cs
      rw [step_prior_charge] at stop
      exact ⟨_,_,ran.trans next,stop⟩
    · exact ⟨ticks,u,ran,by simpa only [FieldRAM.run] using
        (show Banked entry resume cap kn kf (withPriorCharge charge (FieldRAM.step body a)) u by
          rwa [FieldRAM.step,if_pos go])⟩

/-- A second true physical subcall reuses whatever finite contents the even bank
currently holds, preserves the odd archive and adds its actual charge to the
previous phase. No natural or field memory of the caller is presumed zero. -/
theorem restart_bank {F : Type*} [Field F] (P : Program) (body : FieldRAM.Program)
    (entry resume : ℕ) (s : State F) (loc : Placed P entry (bankCode entry resume body))
    (pc : s.pc=entry) (go : s.status=.running) (finite : FiniteMemory s) :
    ∃ I : FieldRAM.Input F, I.fields.length=s.fieldSpace ∧
      (∀ i,(FieldRAM.initial I).naturals i=s.naturals (evenCell i)) ∧
      (∀ i,(FieldRAM.initial I).fields i=s.fields (evenCell i)) ∧
      ∀ n, (FieldRAM.run body I n).status≠.fault →
        ∃ ticks u, DetPath P s u ticks ∧
          Banked entry resume s.fieldSpace (fun j => s.naturals (oddCell j)) (fun j => s.fields (oddCell j))
            (withPriorCharge s.fieldOps (FieldRAM.run body I n)) u := by
  obtain ⟨N,free⟩ := finite.naturals
  let I := evenImage s N
  have hspace : I.fields.length=s.fieldSpace := by simp [I,evenImage]
  obtain ⟨nat,field⟩ := image_cells s N free finite.fields
  refine ⟨I,hspace,nat,field,fun n safe => ?_⟩
  apply bank_costed body P I s loc _ n safe
  refine ⟨?_,go,fun i => (nat i).symm,fun i => (field i).symm,fun _ _ => rfl,fun _ => rfl,?_,?_⟩
  · simp [withPriorCharge,FieldRAM.initial,phasePc,pc]
  · simp [withPriorCharge,FieldRAM.initial]
  · exact le_max_left _ _

end ANTLocal.Ch20.Berlekamp.Handoff
end
