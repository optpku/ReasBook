/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFEntryFlags
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFMachine
open ANTLocal.IntRAM
open AntStatements.Ch15
open SEFCollection SEFProduct
theorem prime_count_bound (y:ℕ):primeCount y ≤ y+1:=by
  simp only [primeCount,primeList,List.length_ofFn,sourceSEFFactorBase]
  exact (Finset.card_filter_le (Finset.range (y+1)) Nat.Prime).trans_eq (Finset.card_range _)
theorem entry_cost (n y:ℕ) (hn:0<n) (hy:0<y):
    SEFEntryFlags.cost n y ≤ 400*(n.size+2)*(y+1)^2:=by
  have nw:=(SEFEntrySource.width_value n hn).1
  have yw:=(SEFEntrySource.width_value y hy).1
  have small:y.size ≤ y:=Nat.size_le.mpr Nat.lt_two_pow_self
  have len:(serialize [(n:ℤ),(y:ℤ)]).length=5+n.size+y.size:=by
    simp [serialize,serializeInteger,nw,yw];omega
  have rows:=prime_count_bound y
  dsimp only [SEFEntryFlags.cost,SEFEntryProgram.cost,SEFInputRelocation.ticks,rowCount]
  rw [len,nw,yw]
  have prod:(y-1)*(10+6*y) ≤ y*(10+6*y):=Nat.mul_le_mul_right _ (by omega)
  nlinarith only [prod,rows,small,Nat.sub_le (5+n.size+y.size) 2,Nat.zero_le (n.size*y),Nat.zero_le (n.size*y^2)]
end ANTLocal.Ch15.SEFMachine
