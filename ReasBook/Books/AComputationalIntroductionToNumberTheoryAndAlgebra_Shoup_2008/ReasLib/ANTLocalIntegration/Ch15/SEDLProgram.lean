/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLFromInput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPacketRuntime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SEDL
import Mathlib.Tactic

/-! The same finite, oracle-free random program meets the source contract on
every valid input and every cutoff, with uniform time and store constants. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLTheorem
open ANTLocal.SEDL ANTLocal.IntRAM ANTLocal.SmoothRelations
open SEDLPacket SEDLRowPack
open scoped ENNReal

theorem program_implements : Implements SEDLPacket.program := by
  refine ⟨100000000,3,storeCoefficient,6,by decide,?_⟩
  intro p q hp hq
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  intro divides simple γ α order_ member y cut small
  have qSmall : q≤p := (Nat.le_of_dvd (by have := hp.two_le;omega) divides).trans (Nat.sub_le ..)
  obtain ⟨rt,t,m,w,time,ran,empty,paid,front⟩ := start_runtime γ α cut qSmall
  let xs := packet p q y γ.val.val α.val.val
  have cap (z : ℕ) (sz : z≤p) : width z≤p.size := by
    rw [width,ANT.Ch4.AdaptiveDivision.binaryDigits_width]
    exact max_le (Nat.size_pos.mpr hp.pos) (Nat.size_le_size sz)
  have bound : entryCost p q y γ.val.val α.val.val≤1000*((primeBase y).card+1)^3*(p.size+2)^3 := by
    apply entry_budget cut small.le
    · exact packet_size hp.pos qSmall small.le (ZMod.val_lt γ.val).le (ZMod.val_lt α.val).le
    · exact cap q qSmall
    · exact cap y small.le
    · exact cap p le_rfl
  exact from_input rt ⟨divides,simple,order_,member,small⟩ cut w xs m t storeCoefficient 6
    (fun _=>(0,0,1)) (empty _) ran (time.trans bound) front paid

end ANTLocal.Ch15.SEDLTheorem
