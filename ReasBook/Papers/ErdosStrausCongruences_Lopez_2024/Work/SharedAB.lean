/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.ESExperiment.Statements
import ErdosStrausCongruences_Lopez_2024.Work.TypeBCore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ESExperiment

/-- The common congruence really produces one shared triple, not merely two
unrelated Type A and Type B solutions. -/
theorem sharedAB_of_divisor {p d : Nat} (hp : 0 < p) (hd : 0 < d)
    (hdiv : (4 * d - 1) ∣ p + 1) : SharedAB p := by
  have hc : (4*d*1-1) ∣ p+1 := by simpa using hdiv
  obtain ⟨hu,he⟩ := swapWitness_spec hp hd (by decide : 0 < (1:Nat)) hc
  let u := SwapWitness p d 1
  change 0 < u at hu
  change 4*(d*(u*1))=p+u+1 at he
  have heq : 4*d*u=p+u+1 := by simpa [Nat.mul_assoc] using he
  refine ⟨d,u,p,d,u,1,?_,hd,hu,by decide,he,?_⟩
  · refine ⟨hd,hu,hp,?_⟩
    calc
      4*(d*(u*p)) = (4*d*u)*p := by ring
      _ = (p+u+1)*p := by rw [heq]
      _ = p*(1+u+p) := by ring
  · simpa only [Nat.mul_one,Nat.one_mul] using
      (show List.Perm [d*u,d*p,d*u*p] [d*u,d*u*p,d*p] from .cons _ (.swap ..))

/-- The x=1 polynomial case in Remark 2 has exactly the required shared
congruence. This is valid beyond primes as soon as p is positive. -/
theorem sharedAB_of_P_one {p y t : Nat} (hp : 0 < p) (he : (p:Int)=P 1 y t) :
    SharedAB p := by
  have hy : 0 < y := by
    by_contra hn
    have hy0 : y=0 := by omega
    subst y
    norm_num [P] at he
    omega
  have hcast : ((4*y-1:Nat):Int)=4*(y:Int)-1 := by omega
  have heqInt : (p:Int)+1=(4*(y:Int)-1)*(2+4*(t:Int)) := by
    rw [he]
    dsimp [P]
    ring
  have heqInt' : ((p+1:Nat):Int) = ((4*y-1:Nat):Int)*((2+4*t:Nat):Int) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,hcast] using heqInt
  have heqNat : p+1=(4*y-1)*(2+4*t) := by exact_mod_cast heqInt'
  exact sharedAB_of_divisor hp hy ⟨2+4*t,heqNat⟩

end ESExperiment
