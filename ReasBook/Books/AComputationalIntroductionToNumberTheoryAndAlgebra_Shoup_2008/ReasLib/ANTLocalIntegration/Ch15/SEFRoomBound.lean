/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFMachineOutput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFWorkBounds
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFMachine
open ANTLocal.IntRAM SEFCollection SEFProduct
theorem room_bound (n y:ℕ) (hn:0<n):
    room n y ≤ 20000*((serialize [(n:ℤ),(y:ℤ)]).length+y+1)^2:=by
  let l:=(serialize [(n:ℤ),(y:ℤ)]).length
  let k:=primeCount y
  have kc:k ≤ y+1:=prime_count_bound y
  have digits:5+(binaryDigits n).length+(binaryDigits y).length=l:=by simp [l,serialize,serializeInteger];omega
  have nw:n.size+1 ≤ l:=by have:=(SEFEntrySource.width_value n hn).1;omega
  have p:0<l:=by omega
  have move:SEFInputRelocation.ticks [(n:ℤ),(y:ℤ)]≤5*l+5:=by dsimp [SEFInputRelocation.ticks,l];omega
  have archive:flags (binaryStop (n.size+1)) y (n.size+1)+rowCount y ≤
      265+30*l+(y+1)+((y+1+2)+1)*(y+1+1)+(y+1+2)*l+(y+1+2)*((y+1+1)+(y+1+2))+(y+1+2):=by
    dsimp only [flags,matrix,roots,exponents,rowCount,rowWidth,columns,binaryStop]
    gcongr
  dsimp only [room]
  change _ ≤ 20000*(l+y+1)^2
  apply le_trans (b:=512*(l+(5*l+5)+1)+(261+l)+(265+30*l+y)+2*y+
      (265+30*l+(y+1)+((y+1+2)+1)*(y+1+1)+(y+1+2)*l+(y+1+2)*((y+1+1)+(y+1+2))+(y+1+2)))
  · dsimp only [binaryStop]
    apply add_le_add _ archive
    dsimp only [binaryStop] at *
    omega
  · ring_nf;omega
theorem setup_bound (n y:ℕ):
    let l:=(serialize [(n:ℤ),(y:ℤ)]).length
    512*(l+SEFInputRelocation.ticks [(n:ℤ),(y:ℤ)]+1)+261+(binaryDigits n).length+(binaryDigits y).length ≤ 4000*(l+1):=by
  dsimp only
  have sum:(serialize [(n:ℤ),(y:ℤ)]).length=5+(binaryDigits n).length+(binaryDigits y).length:=by
    simp [serialize,serializeInteger];omega
  unfold SEFInputRelocation.ticks
  omega
end ANTLocal.Ch15.SEFMachine
