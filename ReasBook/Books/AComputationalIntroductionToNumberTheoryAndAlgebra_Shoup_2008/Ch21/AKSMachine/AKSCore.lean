/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_3_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure

@[expose] public section
namespace AKS.IntProgram

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (registerWrite_path boundedPath_final)

abbrev reg (i : ℕ) := Operand.direct i
abbrev imm (z : ℤ) := Operand.constant z
abbrev dst (i : ℕ) := Destination.direct i
abbrev ind (i : ℕ) := Operand.indirect i

def jump (pc : ℕ) : Instruction := .branch .eq (imm 0) (imm 0) pc
def assign (op : Operand) (i : ℕ) : Instruction := .arithmetic .add op (imm 0) (dst i)

def Placed (P : Program) (pc : ℕ) (xs : Program) : Prop :=
  ∀ i < xs.length, P.getD (pc+i) .halt=xs.getD i .halt

theorem placed_append {P : Program} {pc : ℕ} {xs ys : Program}
    (all : Placed P pc (xs++ys)) : Placed P pc xs ∧ Placed P (pc+xs.length) ys := by
  constructor
  · intro i hi
    have h := all i (by simp;omega)
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left hi] using h
  · intro i hi
    have h := all (xs.length+i) (by simp;omega)
    simpa only [Nat.add_assoc,List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left] using h

theorem branch_path {P : Program} {pc target B : ℕ} {m : Memory} {left right : Operand}
    {op : Comparison} {x y : ℤ} (loc : P.getD pc .halt=.branch op left right target)
    (l : ANTLocal.IntRAM.read m left=some x) (r : ANTLocal.IntRAM.read m right=some y)
    (safe : StoreBound B m) :
    BoundedPath P ⟨pc,m⟩ ⟨if comparison op x y then target else pc+1,m⟩ 1 B := by
  apply unchangedStep _ safe
  unfold step
  rw [loc]
  simp [l,r]

theorem jump_path {P : Program} {pc target B : ℕ} {m : Memory}
    (loc : P.getD pc .halt=jump target) (safe : StoreBound B m) :
    BoundedPath P ⟨pc,m⟩ ⟨target,m⟩ 1 B := by
  exact branch_path (by exact loc) rfl rfl safe

theorem path_bound {P : Program} {s t : State} {ticks B C : ℕ}
    (path : BoundedPath P s t ticks B) (le : B ≤ C) : BoundedPath P s t ticks C := by
  obtain ⟨fuel,count,run,safe⟩ := path
  exact ⟨fuel,count,run,fun time h v hit i => (safe time h v hit i).trans le⟩

theorem path_refl {P : Program} {s : State} {B : ℕ} (sane : StoreBound B s.memory) :
    BoundedPath P s s 0 B := by
  refine ⟨0,le_rfl,rfl,?_⟩
  intro i hi z run
  obtain rfl : i=0 := by omega
  obtain rfl : s=z := Option.some.inj run
  exact sane

abbrev inputBaseReg := (50 : ℕ)
abbrev inputLengthReg := (51 : ℕ)
abbrev workBaseReg := (52 : ℕ)
abbrev orderBoundReg := (53 : ℕ)
abbrev selectedReg := (54 : ℕ)
abbrev residueReg := (55 : ℕ)
abbrev trialReg := (56 : ℕ)

def inputBase (L : ℕ) := 1024+L
def workBase (L : ℕ) := inputBase L + L + 64

def HighBits (m : Memory) : Prop := ∀ i ≥ 259, 0 ≤ m i ∧ m i ≤ 1

def Word (n base : ℕ) (m : Memory) : Prop :=
  ∀ i < n.size, m (base+i) = ((binaryDigits n).getD i 0 : ℤ)

structure SavedInput (n : ℕ) (m : Memory) : Prop where
  base : m inputBaseReg = (inputBase n.size : ℤ)
  length : m inputLengthReg = (n.size : ℤ)
  work : m workBaseReg = (workBase n.size : ℤ)
  order : m orderBoundReg = (degreeBound n : ℤ)
  word : Word n (inputBase n.size) m

theorem SavedInput.frame {n : ℕ} {m z : Memory} (save : SavedInput n m)
    (fixed : ∀ i, (inputBaseReg ≤ i ∧ i ≤ orderBoundReg) ∨
      (inputBase n.size ≤ i ∧ i < inputBase n.size+n.size) → z i=m i) :
    SavedInput n z := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (fixed _ (Or.inl (by decide))).trans save.base
  · exact (fixed _ (Or.inl (by decide))).trans save.length
  · exact (fixed _ (Or.inl (by decide))).trans save.work
  · exact (fixed _ (Or.inl (by decide))).trans save.order
  · intro i hi
    exact (fixed _ (Or.inr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi _⟩)).trans (save.word i hi)

theorem placed_here (xs tail : Program) : Placed (xs++tail) 0 xs :=
  fun i hi => by simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

theorem placed_fetch {P xs : Program} {pc i : ℕ} (atBlock : Placed P pc xs)
    (small : i < xs.length) : P.getD (pc+i) .halt=xs.getD i .halt := atBlock i small

theorem indirect_read {m : Memory} {r i : ℕ} (ptr : m r=(i:ℤ)) :
    ANTLocal.IntRAM.read m (ind r)=some (m i) := by
  simp [ANTLocal.IntRAM.read,ptr]

theorem indirect_address {m : Memory} {r i : ℕ} (ptr : m r=(i:ℤ)) :
    address m (.indirect r)=some i := by simp [address,ptr]

theorem assign_path {P : Program} {pc i B : ℕ} {m : Memory} {p : Operand} {v : ℤ}
    (code : P.getD pc .halt=assign p i) (readV : ANTLocal.IntRAM.read m p=some v)
    (safe : StoreBound B m) (small : v.natAbs ≤ B) :
    BoundedPath P ⟨pc,m⟩ ⟨pc+1,Function.update m i v⟩ 1 B :=
  registerWrite_path code readV rfl (by simp [arithmetic]) rfl safe small

theorem highBits_update {m : Memory} {i : ℕ} {b : ℤ} (old : HighBits m)
    (bitBound : (259 ≤ i) → (0 ≤ b ∧ b ≤ 1)) : HighBits (Function.update m i b) := by
  intro j hj
  by_cases e : j=i
  · subst j
    simpa only [Function.update_self] using bitBound hj
  · simpa only [Function.update_of_ne e] using old j hj

theorem digits_length {n : ℕ} (hn : n≠0) : (binaryDigits n).length=n.size := by
  simp [binaryDigits,hn,Nat.digits_two_eq_bits,Nat.size_eq_bits_len]

theorem binary_digit_lt_two (n i : ℕ) : (binaryDigits n).getD i 0 < 2 := by
  have h : (binaryDigits n).getD i 0 ∈ binaryDigits n ∨ (binaryDigits n).getD i 0 = 0 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : (binaryDigits n)[i]? with
    | none => exact Or.inr rfl
    | some d => exact Or.inl (List.mem_of_getElem? h)
  rcases h with hd|hd
  · by_cases z : n=0
    · simp [binaryDigits,z]
    · exact Nat.digits_lt_base (by decide : 1 < 2) (by simpa [binaryDigits,z] using hd)
  · omega

end AKS.IntProgram
