/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFInputRelocation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_3_2
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFEntrySource
open ANTLocal.IntRAM
open CRT.BitRAM (NaturalWord)

theorem archive_modulus (n y:ℕ) (m:Memory)
    (copied:∀j,2 ≤ j→j<(serialize [(n:ℤ),(y:ℤ)]).length→
      m (j+256)=inputMemory [(n:ℤ),(y:ℤ)] j):
    NaturalWord m 259 ((binaryDigits n).length+1) n:=by
  let ds:List ℤ:=(binaryDigits n).map Int.ofNat
  have source:serialize [(n:ℤ),(y:ℤ)]=[2,0,((binaryDigits n).length:ℤ)]++ds++serializeInteger (y:ℤ):=by
    simp [serialize,serializeInteger,ds]
  have size:(serialize [(n:ℤ),(y:ℤ)]).length=5+(binaryDigits n).length+(binaryDigits y).length:=by
    simp [serialize,serializeInteger];omega
  apply CRT.SerialIO.decoded_naturalWord (by omega)
  · intro i hi
    have c:=copied (i+3) (by omega) (by omega)
    rw [show i+3+256=259+i by omega]at c
    rw [c,inputMemory,source]
    change (ds++serializeInteger (y:ℤ)).getD i 0=((binaryDigits n).getD i 0:ℤ)
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa [ds]using hi)]
    simp only [ds,List.getElem?_map,List.getD_eq_getElem?_getD]
    cases (binaryDigits n)[i]? <;> rfl
  · intro i lo hi
    have eq:i=(binaryDigits n).length:=by omega
    subst i
    have c:=copied ((binaryDigits n).length+3) (by omega) (by omega)
    rw [show (binaryDigits n).length+3+256=259+(binaryDigits n).length by omega]at c
    rw [c,inputMemory,source]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_right,ds,serializeInteger]

theorem archive_y (n y:ℕ) (m:Memory)
    (copied:∀j,2 ≤ j→j<(serialize [(n:ℤ),(y:ℤ)]).length→
      m (j+256)=inputMemory [(n:ℤ),(y:ℤ)] j):
    m (260+(binaryDigits n).length)=((binaryDigits y).length:ℤ) ∧
      ∀i<(binaryDigits y).length,m (261+(binaryDigits n).length+i)=((binaryDigits y).getD i 0:ℤ):=by
  simpa only [Int.natAbs_natCast]using
    ANT.Ch4.TwoSquaresMachine.BankLayout.relocated_generator (n:ℤ) (y:ℤ) m copied

theorem width_value (n:ℕ) (pos:0<n):
    (binaryDigits n).length=n.size ∧ 0<n.size+1 ∧ 2*n ≤ 2^(n.size+1) ∧ 2^(n.size+1) ≤ 4*n:=by
  have small:=Nat.lt_size_self n
  have high:2^(n.size-1) ≤ n:=Nat.lt_size.mp (by have:=Nat.size_pos.mpr pos;omega)
  have sizePos:0<n.size:=Nat.size_pos.mpr pos
  have digits:(binaryDigits n).length=n.size:=by
    rw [ANT.Ch4.AdaptiveDivision.binaryDigits_width]
    omega
  refine ⟨digits,by omega,?_,?_⟩
  · rw [pow_succ];omega
  · have eq:n.size+1=(n.size-1)+2:=by omega
    rw [eq,pow_add];norm_num;omega
end ANTLocal.Ch15.SEFEntrySource
end
