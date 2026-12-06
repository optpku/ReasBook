/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.Complete
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandTables
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RandomBankContract
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open EqualDegreeOutput Polynomial ANTLocal.Computation EDFMachine Berlekamp Berlekamp.Handoff
open scoped ENNReal

def operandLimit (w : ℕ) := 512*w
abbrev qWord := 151
abbrev wWord := 153
abbrev blocksWord := 155
abbrev todoWord := 157
abbrev bandH := 159
abbrev bandA := 161
abbrev outputH := 163
abbrev outputA := 165
abbrev outWords := 167
abbrev outCells := 169

theorem bank_of_operand {F : Type*} [Field F] [Fintype F] (s : State F) (e ret q k : ℕ) (f : F[X])
    (pc : s.pc=e) (go : s.status=.running) (mem : FiniteMemory s)
    (n0 : s.naturals 0=k) (n1 : s.naturals 2=q) (n2 : s.naturals 4=f.natDegree+1)
    (data : ∀ i,s.fields (2*i)=(polynomialCoefficients f)[i]?.getD 0) :
    ∃ ns : List ℕ, Banked e ret s.fieldSpace (fun i => s.naturals (oddCell i)) (fun i => s.fields (oddCell i))
      (withPriorCharge s.fieldOps (FieldRAM.initial (callerInput k q f ns))) s := by
  obtain ⟨N,bound⟩:=mem.naturals
  let ns:=List.ofFn (fun i : Fin N => s.naturals (2*(i.val+3)))
  refine ⟨ns,pc.trans (by simp [phasePc,withPriorCharge,FieldRAM.initial]),go,?_,data,
    fun _ _=>rfl,fun _=>rfl,by simp [withPriorCharge,FieldRAM.initial],le_max_left _ _⟩
  intro i
  match i with
  | 0 => exact n0
  | 1 => exact n1
  | 2 => exact n2
  | i+3 =>
    change s.naturals (2*(i+3))=(ns[i]?).getD 0
    by_cases hi : i<N
    · simp [ns,List.getElem?_ofFn,hi]
    · simpa [ns,List.getElem?_ofFn,hi] using bound (2*(i+3)) (by omega)

def bandTape (q : ℕ) : Program := if q%2=0 then CompactFactor.tape false else CompactFactor.tape true

theorem tape_for_band {F : Type*} [Field F] [Fintype F] (f : F[X]) (k : ℕ) (ns : List ℕ)
    (good : Band f k) :
    CountedRandomFieldRAM.LasVegasWithin (bandTape (Fintype.card F)) (callerInput k (Fintype.card F) f ns)
      (factorSpec f k) (846*k*f.natDegree^2*Nat.size (Fintype.card F)) (161*(f.natDegree+1)) := by
  by_cases even : Fintype.card F%2=0
  · have ch : ringChar F=2 := by
      by_contra other
      have odd:=FiniteField.odd_card_of_char_ne_two (F:=F) other
      omega
    rw [bandTape,if_pos even]
    exact CompactFactor.compact_edf_caller false ch f k good.monic good.squarefree good.positive good.index good.factors ns
  · have two : 2≤ringChar F := (CharP.char_is_prime F (ringChar F)).two_le
    have ne : ringChar F≠2 := by
      intro hc
      obtain ⟨a,hq⟩:=characteristicTwo_width (F:=F) hc
      have nonzero : 0 < fieldWidth F := a
      have ex : Fintype.card F=2^fieldWidth F := hq
      obtain ⟨w,ew⟩:=Nat.exists_eq_succ_of_ne_zero nonzero.ne'
      rw [ex,ew,pow_succ,Nat.mul_mod] at even
      simp at even
    rw [bandTape,if_neg even]
    exact CompactFactor.compact_edf_caller true (show 2<ringChar F by omega) f k good.monic good.squarefree good.positive good.index good.factors ns
end ANTLocal.Ch20.CantorZassenhaus
