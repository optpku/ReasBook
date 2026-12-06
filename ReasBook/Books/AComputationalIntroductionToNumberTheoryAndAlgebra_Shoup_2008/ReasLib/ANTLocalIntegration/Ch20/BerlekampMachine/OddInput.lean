/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.OddBank
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Control
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff.Odd
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.B2Machine Polynomial

def setup : List NatCommand := [.constant 16 0,.constant 14 1,.add 8 1 16,.add 3 1 16,.add 1 0 16]
def pointers : List NatCommand := [.sub 8 8 14,.add 12 8 8,.add 12 12 14]
def scatter (e : ℕ) : Program := [det (.branchNatEq 8 16 (e+6) (e+1))] ++
  (controlCode pointers ++ deterministic [.fieldMove 12 8,.jump e])
def oddInput : Program := controlCode setup ++ scatter 5

private structure Cursor {F : Type*} [Zero F] (e w j : ℕ) (input : FieldRAM.Input F) (s : State F) : Prop where
  pc : s.pc=e
  live : s.status=.running
  count : s.naturals 8=j
  zero : s.naturals 16=0
  one : s.naturals 14=1
  nat : ∀ i, s.naturals (workCell i)=(FieldRAM.initial input).naturals i
  low : ∀ i, i<j → s.fields i=(FieldRAM.initial input).fields i
  odd : ∀ i, j ≤ i → s.fields (workCell i)=(FieldRAM.initial input).fields i
  raw : ∀ i, s.fields (keepCell i)=(FieldRAM.initial input).fields (keepCell i)
  high : ∀ i, 16 < keepCell i → s.naturals (keepCell i)=0
  cost : s.fieldOps=0
  space : s.fieldSpace≤2*w

private theorem cycle {F : Type*} [Field F] (P : Program) (e w j : ℕ) (I : FieldRAM.Input F)
    (s : State F) (h : Cursor e w (j+1) I s) (fit : j<w) (loc : Placed P e (scatter e)) :
    ∃ z, DetPath P s z 6 ∧ Cursor e w j I z := by
  obtain ⟨first,body⟩ := placed_append loc
  obtain ⟨ptr,tail⟩ := placed_append body
  have branch : P[e]?=some (det (.branchNatEq 8 16 (e+6) (e+1))) := by simpa using first 0 (by simp)
  have cont := eq_branch_run P s branch h.pc h.live
  rw [if_neg (by rw [h.count,h.zero];omega)] at cont
  let a := {s with pc:=e+1}
  let b := controlState pointers a
  have go : DetPath P a b 3 := control_run P (e+1) pointers a ptr rfl h.live
  have pos : b.pc=e+4 := by simp [b,a,controlState,pointers,NatCommand.apply]
  have js : b.naturals 8=j := by simp [b,a,controlState,pointers,NatCommand.apply,NatCommand.effect,h.count,h.one]
  have jd : b.naturals 12=workCell j := by simp [b,a,controlState,pointers,NatCommand.apply,NatCommand.effect,h.count,h.one,workCell];omega
  have frame (i : ℕ) (u : i≠8) (v : i≠12) : b.naturals i=s.naturals i := by
    simp [b,a,controlState,pointers,NatCommand.apply,NatCommand.effect,Function.update_of_ne,u,v]
  let c := FieldRAM.nextField b (workCell j) (s.fields j) [j] 0
  have read : P[b.pc]?=some (det (.fieldMove 12 8)) := by rw [pos];exact loc 4 (by change 4<6;decide)
  have move : DetPath P b c 1 := DetPath.one read (by simp [FieldRAM.step,h.live,show b.status=.running from h.live,det_fetch read,c,jd,js];rfl)
  have back : P[e+5]?=some (det (.jump e)) := loc 5 (by change 5<6;decide)
  have pcC : c.pc=e+5 := by change b.pc+1=_;omega
  have last := jump_run P c back pcC h.live
  refine ⟨_,cont.trans (go.trans (move.trans last)),?_,h.live,js,(frame _ (by decide) (by decide)).trans h.zero,
    (frame _ (by decide) (by decide)).trans h.one,?_,?_,?_,?_,?_,h.cost,?_⟩
  · rfl
  · intro i
    exact (frame _ (by unfold workCell;omega) (by unfold workCell;omega)).trans (h.nat i)
  · intro i hi
    change Function.update s.fields (workCell j) (s.fields j) i=_
    rw [Function.update_of_ne (by unfold workCell;omega)]
    exact h.low i (by omega)
  · intro i hi
    change Function.update s.fields (workCell j) (s.fields j) (workCell i)=_
    rcases eq_or_lt_of_le hi with rfl|lt
    · rw [Function.update_self];exact h.low _ (by omega)
    · rw [Function.update_of_ne (by unfold workCell;omega)];exact h.odd _ (by omega)
  · intro i
    change Function.update s.fields (workCell j) (s.fields j) (keepCell i)=_
    rw [Function.update_of_ne (by unfold workCell keepCell;omega),h.raw]
  · intro i hi
    exact (frame _ (by omega) (by omega)).trans (h.high _ hi)
  · change max (max s.fieldSpace (workCell j+1)) (j+1)≤2*w
    have := h.space
    unfold workCell
    omega

private theorem loop {F : Type*} [Field F] (P : Program) (e w : ℕ) (I : FieldRAM.Input F)
    (loc : Placed P e (scatter e)) (j : ℕ) (fit : j≤w) (s : State F) (h : Cursor e w j I s) :
    ∃ n z, DetPath P s z n ∧ Cursor (e+6) w 0 I z := by
  induction j generalizing s with
  | zero =>
    have first : P[e]?=some (det (.branchNatEq 8 16 (e+6) (e+1))) := by
      simpa [scatter] using loc 0 (by change 0<6;decide)
    have out := eq_branch_run P s first h.pc h.live
    rw [if_pos (h.count.trans h.zero.symm)] at out
    exact ⟨1,_,out,⟨rfl,h.live,h.count,h.zero,h.one,h.nat,h.low,h.odd,h.raw,h.high,h.cost,h.space⟩⟩
  | succ j ih =>
    obtain ⟨u,p,t⟩ := cycle P e w j I s h fit loc
    obtain ⟨n,z,m,v⟩ := ih (by omega) u t
    exact ⟨_,z,p.trans m,v⟩

/-- Backwards scattering from the original field input into the odd lane
does not modify a single even field, or a natural with address above 16. -/
theorem input_run {F : Type*} [Field F] [Fintype F] (P : Program) (f : F[X])
    (loc : Placed P 0 oddInput) (resume : ℕ) :
    let I := polynomialInput [Fintype.card F] [f]
    let w := f.natDegree+1
    ∃ n s kn, DetPath P (FieldRAM.initial I) s n ∧
      Banked 11 resume (2*w) kn (fun i => (FieldRAM.initial I).fields (keepCell i)) (FieldRAM.initial I) s ∧
      ∀ i, 16 < keepCell i → kn i=0 := by
  let q := Fintype.card F
  let w := f.natDegree+1
  let I := polynomialInput [q] [f]
  let s := FieldRAM.initial I
  let a := controlState setup s
  obtain ⟨prep,body⟩ := placed_append loc
  have introPath : DetPath P s a 5 := control_run P 0 setup s prep rfl rfl
  have n0 : s.naturals 0=q := rfl
  have n1 : s.naturals 1=w := rfl
  have natZero (i : ℕ) (hi : 2 ≤ i) : s.naturals i=0 := by
    change [q,w][i]?.getD 0=0
    rw [List.getElem?_eq_none (by simpa using hi)];rfl
  have fieldZero (i : ℕ) (hi : w ≤ i) : s.fields i=0 := by
    change (polynomialCoefficients f++[])[i]?.getD 0=0
    rw [List.append_nil,List.getElem?_eq_none (by simpa [polynomialCoefficients,w] using hi)];rfl
  have initial : Cursor 5 w w I a := by
    constructor
    · rfl
    · rfl
    · simp [a,setup,controlState,NatCommand.apply,NatCommand.effect,n1]
    · simp [a,setup,controlState,NatCommand.apply,NatCommand.effect]
    · simp [a,setup,controlState,NatCommand.apply,NatCommand.effect]
    · intro i
      change a.naturals (workCell i)=s.naturals i
      match i with
      | 0 => simp [a,setup,controlState,NatCommand.apply,NatCommand.effect,workCell]
      | 1 => simp [a,setup,controlState,NatCommand.apply,NatCommand.effect,workCell]
      | i+2 => simp (disch := omega) [a,setup,controlState,NatCommand.apply,NatCommand.effect,workCell,natZero]
    · intro i hi;rfl
    · intro i hi
      exact (fieldZero (workCell i) (by unfold workCell;omega)).trans (fieldZero i hi).symm
    · intro i;rfl
    · intro i hi
      simp (disch := omega) [a,setup,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,natZero]
    · rfl
    · change (polynomialCoefficients f++[]).length≤2*w
      simp [polynomialCoefficients,w]
  obtain ⟨n,z,p,out⟩ := loop P 5 w I body w (Nat.le_refl _) a initial
  exact ⟨_,z,fun i => z.naturals (keepCell i),introPath.trans p,
    ⟨out.pc,out.live,out.nat,fun i => out.odd _ (Nat.zero_le _),fun _ _ => rfl,out.raw,
      out.cost,out.space.trans (le_max_left _ _)⟩,out.high⟩
end ANTLocal.Ch20.Berlekamp.Handoff.Odd
end
