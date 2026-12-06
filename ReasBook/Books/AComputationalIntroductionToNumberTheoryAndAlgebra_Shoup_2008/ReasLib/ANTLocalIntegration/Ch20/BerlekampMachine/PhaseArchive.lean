/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PhaseIsolation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Control
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.B2Machine

def privateBase (w : ℕ) := (w-1)^2+w

def archiveSetup : List NatCommand :=
  [.constant 3 0,.add 7 0 3,.add 9 1 3,.add 2 1 3,.add 11 1 3,.constant 13 1,
    .sub 15 1 13,.mul 15 15 15,.add 15 15 1]

def archiveDestinations : List NatCommand :=
  [.sub 11 11 13,.add 17 15 11,.add 17 17 17,.add 17 17 13,.add 19 11 11]

def archiveLoop (e : ℕ) : Program :=
  [det (.branchNatEq 11 3 (e+9) (e+1))] ++ controlCode archiveDestinations ++
    deterministic [.fieldMove 17 11,.fieldMove 19 11,.jump e]

def archiveInput : Program := controlCode archiveSetup ++ archiveLoop 9

/-- The matrix phase reserves its square of field addresses. The SFD phase
only needs a second copy of the dense input beside the even bank. -/
def archiveBaseFor (matrix : Bool) (w : ℕ) := if matrix then privateBase w else w

def archiveSetupFor (matrix : Bool) : List NatCommand :=
  if matrix then archiveSetup else
    [.constant 3 0,.add 7 0 3,.add 9 1 3,.add 2 1 3,.add 11 1 3,.constant 13 1,
      .sub 15 1 13,.constant 15 0,.add 15 15 1]

def archiveInputFor (matrix : Bool) : Program := controlCode (archiveSetupFor matrix) ++ archiveLoop 9

private structure ArchiveAt (matrix : Bool) {F : Type*} [Zero F] (e w q j : ℕ) (input : FieldRAM.Input F) (s : State F) : Prop where
  pc : s.pc=e
  live : s.status=.running
  count : s.naturals 11=j
  zero : s.naturals 3=0
  one : s.naturals 13=1
  savedQ : s.naturals 7=q
  savedW : s.naturals 9=w
  base : s.naturals 15=archiveBaseFor matrix w
  nat : ∀ i, s.naturals (evenCell i)=(FieldRAM.initial input).naturals i
  low : ∀ i, i<j → s.fields i=(FieldRAM.initial input).fields i
  even : ∀ i, j ≤ i → s.fields (evenCell i)=(FieldRAM.initial input).fields i
  saved : ∀ i, j ≤ i → i<w → s.fields (oddCell (archiveBaseFor matrix w+i))=(FieldRAM.initial input).fields i
  free : s.fieldOps=0
  space : s.fieldSpace ≤ 2*(archiveBaseFor matrix w+w)
  matrix : j<w → archiveBaseFor matrix w ≤ s.fieldSpace

private theorem one_move {F : Type*} [Field F] (P : Program) (a : State F) {d c : ℕ}
    (fetch : P[a.pc]?=some (det (.fieldMove d c))) (run : a.status=.running) :
    DetPath P a (FieldRAM.nextField a (a.naturals d) (a.fields (a.naturals c)) [a.naturals c] 0) 1 := by
  apply DetPath.one fetch
  simp [FieldRAM.step,run,det_fetch fetch]

private theorem archive_one {matrix : Bool} {F : Type*} [Field F] (P : Program) (e w q j : ℕ)
    (input : FieldRAM.Input F) (s : State F) (h : ArchiveAt matrix e w q (j+1) input s)
    (fit : j+1 ≤ w) (loc : Placed P e (archiveLoop e)) :
    ∃ z, DetPath P s z 9 ∧ ArchiveAt matrix e w q j input z := by
  have loc0 : P[e]?=some (det (.branchNatEq 11 3 (e+9) (e+1))) := by simpa [archiveLoop] using loc 0 (by change 0 < 9; decide)
  have br := eq_branch_run P s loc0 h.pc h.live
  rw [if_neg (by rw [h.count,h.zero];omega)] at br
  let a := {s with pc:=e+1}
  have controls : Placed P (e+1) (controlCode archiveDestinations) := by
    have pre : Placed P e (([det (.branchNatEq 11 3 (e+9) (e+1))]++controlCode archiveDestinations)
        ++deterministic [.fieldMove 17 11,.fieldMove 19 11,.jump e]) := loc
    exact (placed_append (placed_append pre).1).2
  let b := controlState archiveDestinations a
  have prepare : DetPath P a b 5 := control_run P _ _ _ controls rfl h.live
  have ptr : b.naturals 17=oddCell (archiveBaseFor matrix w+j) ∧ b.naturals 19=evenCell j ∧
      b.naturals 11=j ∧ b.pc=e+6 := by
    simp [b,a,controlState,archiveDestinations,NatCommand.apply,NatCommand.effect,h.count,h.one,h.base,
      oddCell,evenCell] <;> omega
  obtain ⟨archiveAddr,evenAddr,srcAddr,pcB⟩ := ptr
  let c := FieldRAM.nextField b (b.naturals 17) (b.fields (b.naturals 11)) [b.naturals 11] 0
  have fetch6 : P[b.pc]?=some (det (.fieldMove 17 11)) := by rw [pcB];exact loc 6 (by change 6 < 9; decide)
  have toC : DetPath P b c 1 := one_move P b fetch6 h.live
  let d := FieldRAM.nextField c (c.naturals 19) (c.fields (c.naturals 11)) [c.naturals 11] 0
  have pcC : c.pc=e+7 := by change b.pc+1=_;omega
  have fetch7 : P[c.pc]?=some (det (.fieldMove 19 11)) := by rw [pcC];exact loc 7 (by change 7 < 9; decide)
  have toD : DetPath P c d 1 := one_move P c fetch7 h.live
  have pcD : d.pc=e+8 := by change c.pc+1=_;omega
  have back : P[e+8]?=some (det (.jump e)) := loc 8 (by change 8 < 9; decide)
  have stop := jump_run P d back pcD h.live
  refine ⟨_,br.trans (prepare.trans (toC.trans (toD.trans stop))),?_⟩
  have baseGe : w ≤ archiveBaseFor matrix w := by cases matrix <;> simp [archiveBaseFor,privateBase]
  have lowJ := h.low j (by omega)
  have src : b.fields (b.naturals 11)=(FieldRAM.initial input).fields j := by rw [srcAddr];exact lowJ
  have srcC : c.fields (c.naturals 11)=(FieldRAM.initial input).fields j := by
    change Function.update b.fields (b.naturals 17) _ (b.naturals 11)=_
    rw [archiveAddr,srcAddr,Function.update_of_ne (by dsimp [oddCell];omega)]
    exact lowJ
  have bnat (i : ℕ) (i11 : i ≠ 11) (i17 : i ≠ 17) (i19 : i ≠ 19) :
      b.naturals i=s.naturals i := by
    simp [b,a,controlState,archiveDestinations,NatCommand.apply,NatCommand.effect,i11,i17,i19]
  constructor
  · rfl
  · exact h.live
  · exact srcAddr
  · exact (bnat _ (by decide) (by decide) (by decide)).trans h.zero
  · exact (bnat _ (by decide) (by decide) (by decide)).trans h.one
  · exact (bnat _ (by decide) (by decide) (by decide)).trans h.savedQ
  · exact (bnat _ (by decide) (by decide) (by decide)).trans h.savedW
  · exact (bnat _ (by decide) (by decide) (by decide)).trans h.base
  · intro i; exact (bnat _ (by unfold evenCell;omega) (by unfold evenCell;omega) (by unfold evenCell;omega)).trans (h.nat i)
  · intro i lo
    change Function.update (Function.update b.fields (b.naturals 17) _) (b.naturals 19) _ i=_
    rw [evenAddr,archiveAddr,Function.update_of_ne (by unfold evenCell;omega),
      Function.update_of_ne (by unfold oddCell;omega)]
    exact h.low i (by omega)
  · intro i hi
    change Function.update (Function.update b.fields (b.naturals 17) _) (b.naturals 19) _ (evenCell i)=_
    rcases eq_or_lt_of_le hi with rfl|lt
    · rw [evenAddr,Function.update_self];exact srcC
    · rw [evenAddr,archiveAddr,Function.update_of_ne (by unfold evenCell;omega),
        Function.update_of_ne (by unfold evenCell oddCell;omega)]
      exact h.even i (by omega)
  · intro i hi top
    change Function.update (Function.update b.fields (b.naturals 17) _) (b.naturals 19) _
      (oddCell (archiveBaseFor matrix w+i))=_
    rw [evenAddr,archiveAddr,Function.update_of_ne (by unfold evenCell oddCell;omega)]
    rcases eq_or_lt_of_le hi with rfl|lt
    · rw [Function.update_self];exact src
    · rw [Function.update_of_ne (by unfold oddCell;omega)];exact h.saved i (by omega) top
  · exact h.free
  · change max (max (max (max s.fieldSpace (b.naturals 17+1)) (b.naturals 11+1))
        (b.naturals 19+1)) (b.naturals 11+1) ≤ _
    rw [archiveAddr,evenAddr,srcAddr]
    have := h.space
    unfold oddCell evenCell
    omega
  · intro _
    change _ ≤ max (max (max (max s.fieldSpace (b.naturals 17+1)) (b.naturals 11+1))
        (b.naturals 19+1)) (b.naturals 11+1)
    rw [archiveAddr];unfold oddCell;omega

private theorem archive_loop {matrix : Bool} {F : Type*} [Field F] (P : Program) (e w q : ℕ)
    (input : FieldRAM.Input F) (loc : Placed P e (archiveLoop e)) (j : ℕ) (fit : j ≤ w)
    (s : State F) (h : ArchiveAt matrix e w q j input s) :
    ∃ n z, DetPath P s z n ∧ ArchiveAt matrix (e+9) w q 0 input z := by
  induction j generalizing s with
  | zero =>
    have fetch : P[e]?=some (det (.branchNatEq 11 3 (e+9) (e+1))) := by
      simpa [archiveLoop] using loc 0 (by change 0<9;decide)
    have last := eq_branch_run P s fetch h.pc h.live
    rw [if_pos (h.count.trans h.zero.symm)] at last
    exact ⟨1,_,last,⟨rfl,h.live,h.count,h.zero,h.one,h.savedQ,h.savedW,h.base,h.nat,h.low,
      h.even,h.saved,h.free,h.space,h.matrix⟩⟩
  | succ j ih =>
    obtain ⟨mid,run,atMid⟩ := archive_one P e w q j input s h fit loc
    obtain ⟨n,z,more,ready⟩ := ih (by omega) mid atMid
    exact ⟨_,z,run.trans more,ready⟩

/-- Scatter the public dense input into B1's even bank and preserve a second
copy after the matrix range for B2. The copy operates on actual field cells. -/
theorem archive_input_run_for (matrix : Bool) {F : Type*} [Field F] [Fintype F] (P : Program)
    (f : F[X]) (loc : Placed P 0 (archiveInputFor matrix)) (resume : ℕ) :
    let input := polynomialInput [Fintype.card F] [f]
    let w := f.natDegree+1
    ∃ (n : ℕ) (s : State F) (ks : ℕ → ℕ) (fs : ℕ → F),
      DetPath P (FieldRAM.initial input) s n ∧ Banked 18 resume (2*(archiveBaseFor matrix w+w)) ks fs (FieldRAM.initial input) s ∧
      ks 3=Fintype.card F ∧ ks 4=w ∧ ks 7=archiveBaseFor matrix w ∧
      (∀ i, i<w → fs (archiveBaseFor matrix w+i)=f.coeff i) ∧ archiveBaseFor matrix w ≤ s.fieldSpace := by
  let w := f.natDegree+1
  let q := Fintype.card F
  let input := polynomialInput [q] [f]
  let s := FieldRAM.initial input
  let a := controlState (archiveSetupFor matrix) s
  obtain ⟨setup,loop⟩ := placed_append loc
  have prepare : DetPath P s a 9 := by
    cases matrix <;> exact control_run P _ _ _ setup rfl rfl
  have n0 : s.naturals 0=q := rfl
  have n1 : s.naturals 1=w := rfl
  have empty (i : ℕ) (hi : w ≤ i) : s.fields i=0 := by
    change (polynomialCoefficients f ++ [])[i]?.getD 0=0
    rw [List.append_nil,List.getElem?_eq_none (by simpa [polynomialCoefficients,w] using hi)]
    rfl
  have natEmpty (i : ℕ) (hi : 2 ≤ i) : s.naturals i=0 := by
    change [q,w][i]?.getD 0=0
    rw [List.getElem?_eq_none (by simpa using hi)]
    rfl
  have atA : ArchiveAt matrix 9 w q w input a := by
    constructor
    · cases matrix <;> rfl
    · cases matrix <;> rfl
    · cases matrix <;> simp [a,archiveSetupFor,archiveBaseFor,archiveSetup,controlState,NatCommand.apply,NatCommand.effect,n1]
    · cases matrix <;> simp [a,archiveSetupFor,archiveBaseFor,archiveSetup,controlState,NatCommand.apply,NatCommand.effect]
    · cases matrix <;> simp [a,archiveSetupFor,archiveBaseFor,archiveSetup,controlState,NatCommand.apply,NatCommand.effect]
    · cases matrix <;> simp [a,archiveSetupFor,archiveBaseFor,archiveSetup,controlState,NatCommand.apply,NatCommand.effect,n0]
    · cases matrix <;> simp [a,archiveSetupFor,archiveBaseFor,archiveSetup,controlState,NatCommand.apply,NatCommand.effect,n1]
    · cases matrix <;> simp [a,archiveSetupFor,archiveBaseFor,archiveSetup,controlState,NatCommand.apply,NatCommand.effect,n1,privateBase,pow_two]
    · intro i
      match i with
      | 0 => cases matrix <;> exact n0
      | 1 => cases matrix <;> simp [a,archiveSetupFor,archiveSetup,controlState,NatCommand.apply,NatCommand.effect,evenCell,n1,s,input,q,w,polynomialInput,FieldRAM.initial]
      | i+2 =>
        change a.naturals (evenCell (i+2))=s.naturals (i+2)
        cases matrix <;> simp (disch := omega) [a,archiveSetupFor,archiveSetup,controlState,NatCommand.apply,NatCommand.effect,
          evenCell,Function.update_of_ne,natEmpty]
    · intro _ _; cases matrix <;> rfl
    · intro i hi; cases matrix <;> exact (empty (evenCell i) (by unfold evenCell;omega)).trans (empty i hi).symm
    · intro i hi fail;omega
    · cases matrix <;> rfl
    · cases matrix <;> change (polynomialCoefficients f ++ []).length ≤ _ <;>
         simp [polynomialCoefficients,w,archiveBaseFor,privateBase] <;> omega
    · omega
  have clock : 0+(controlCode (archiveSetupFor matrix)).length=9 := by cases matrix <;> rfl
  rw [clock] at loop
  obtain ⟨n,z,run,ready⟩ := archive_loop P 9 w q input loop w (Nat.le_refl _) a atA
  let kn := fun i => z.naturals (oddCell i)
  let kf := fun i => z.fields (oddCell i)
  refine ⟨_,z,kn,kf,prepare.trans run,⟨ready.pc,ready.live,ready.nat,fun i => ready.even i (Nat.zero_le _),
    fun _ _ => rfl,fun _ => rfl,ready.free,ready.space.trans (le_max_left _ _)⟩,
    ready.savedQ,ready.savedW,ready.base,?_,ready.matrix (Nat.zero_lt_succ _)⟩
  intro i hi
  have val := ready.saved i (Nat.zero_le _) hi
  change _=(polynomialCoefficients f++[])[i]?.getD 0 at val
  have good : i < (polynomialCoefficients f).length := by
    simpa only [polynomialCoefficients,List.length_ofFn] using hi
  rw [List.append_nil,List.getElem?_eq_getElem good,Option.getD_some] at val
  exact val.trans (by simp only [polynomialCoefficients,List.getElem_ofFn])

theorem archive_input_run {F : Type*} [Field F] [Fintype F] (P : Program)
    (f : F[X]) (loc : Placed P 0 archiveInput) (resume : ℕ) :
    let input := polynomialInput [Fintype.card F] [f]
    let w := f.natDegree+1
    ∃ (n : ℕ) (s : State F) (ks : ℕ → ℕ) (fs : ℕ → F),
      DetPath P (FieldRAM.initial input) s n ∧ Banked 18 resume (2*(privateBase w+w)) ks fs (FieldRAM.initial input) s ∧
      ks 3=Fintype.card F ∧ ks 4=w ∧ ks 7=privateBase w ∧
      (∀ i, i<w → fs (privateBase w+i)=f.coeff i) ∧ privateBase w ≤ s.fieldSpace := archive_input_run_for true P f loc resume

end ANTLocal.Ch20.Berlekamp.Handoff
end
