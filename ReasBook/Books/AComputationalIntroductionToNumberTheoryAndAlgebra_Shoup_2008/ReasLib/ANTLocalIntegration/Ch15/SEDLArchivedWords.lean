/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLInputProgram
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_3_2
import Mathlib.Tactic

/-! Recover every input parameter from the relocated five-field packet by its
own sign/length header. Numeric zero and the last payload need no padding. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLInput
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open CRT.BitRAM (NaturalWord)

def headerOffset (pre : List ℤ) := (pre.flatMap serializeInteger).length+2

theorem archived_word {m : Memory} (pre rest : List ℤ) (n base : ℕ)
    (copy : ∀ j, 2 ≤ j → j < (serialize (pre++(n:ℤ)::rest)).length →
      m (base+j)=inputMemory (pre++(n:ℤ)::rest) j) :
    m (base+headerOffset pre)=((binaryDigits n).length:ℤ) ∧
    NaturalWord m (base+headerOffset pre+1) (binaryDigits n).length n := by
  let L := (pre.flatMap serializeInteger).length
  let w := (binaryDigits n).length
  have size : (serialize (pre++(n:ℤ)::rest)).length=L+3+w+(rest.flatMap serializeInteger).length := by
    simp [serialize,List.flatMap_append,serializeInteger,L,w]; omega
  have source := (encoded_chain pre ((n:ℤ)::rest)).1
  have hdr : headerOffset pre=L+2 := rfl
  constructor
  · rw [copy _ (by rw [hdr]; omega) (by rw [hdr,size]; omega)]
    simpa only [headerOffset,Int.natAbs_natCast] using source
  apply CRT.SerialIO.decoded_naturalWord le_rfl
  · intro i hi
    have C := copy (L+3+i) (by omega) (by rw [size];change i<w at hi; omega)
    rw [show base+headerOffset pre+1+i=base+(L+3+i) by rw [hdr];omega,C]
    rw [show L+3+i=(L+(2+i))+1 by omega]
    simp only [inputMemory,serialize,List.flatMap_append,List.flatMap_cons]
    change ((pre.flatMap serializeInteger)++(serializeInteger (n:ℤ)++rest.flatMap serializeInteger)).getD
      (L+(2+i)) 0=_
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (show (pre.flatMap serializeInteger).length≤L+(2+i) by change L≤_; omega),
      show L+(2+i)-(pre.flatMap serializeInteger).length=2+i by change L+(2+i)-L=_;omega]
    rw [show 2+i=i+1+1 by omega]
    change ((((binaryDigits n).map Int.ofNat)++rest.flatMap serializeInteger)[i]?).getD 0=_
    rw [List.getElem?_append_left (by simpa using hi)]
    simp only [List.getElem?_map]
    cases (binaryDigits n)[i]? <;> rfl
  · intro j lo hi
    omega

/-- From the ordinary initial machine each requested natural parameter already
has a valid binary-word witness in the preserved copy of the actual input. -/
theorem input_words_run (P : Program) (xs : List ℤ) (five : xs.length=5) (loc : Placed P 0 inputCode) :
    let l := (serialize xs).length
    ∃ z, BoundedPath P ⟨0,inputMemory xs⟩ ⟨20,z⟩ (5*l+16) (storeCap l) ∧
      z 0=((archive l+1:ℕ):ℤ) ∧ z 1=1 ∧
      ∀ (pre rest : List ℤ) (n : ℕ), xs=pre++(n:ℤ)::rest →
        z (archive l+headerOffset pre)=((binaryDigits n).length:ℤ) ∧
        NaturalWord z (archive l+headerOffset pre+1) (binaryDigits n).length n := by
  obtain ⟨z,path,r₀,r₁,copy,_⟩ := input_run P xs five loc
  refine ⟨z,path,r₀,r₁,?_⟩
  intro pre rest n eq
  subst xs
  exact archived_word pre rest n _ copy

end ANTLocal.Ch15.SEDLInput
end
