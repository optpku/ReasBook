/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddPower
import Mathlib.Tactic
@[expose] public section
open Polynomial ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.EDFMachine (TraceTrialResult TracePorts TraceMemory traceGcdCode traceDivideCode
  traceGcd_correct traceDivide_correct traceTrialBudget traceSplit_normalizes)
namespace ANTLocal.Ch20.CantorZassenhaus
variable {F : Type*} [Field F] [Fintype F]

def oddTrialCode (e ret : ℕ) : Program :=
  oddPowerCode e ++ traceGcdCode (e+191) ++ traceDivideCode (e+284) ret

/-- Taking the monic gcd of the reduced operand gives exactly the same
split as equation (20.5) in the book. -/
theorem odd_monicGCD [DecidableEq F] (f a : F[X]) (q k : ℕ) :
    monicGCD (splitResidue f a q k) f=monicGCD (a^oddExponent q k-1) f := by
  let u:=splitResidue f a q k
  let v:=a^oddExponent q k-1
  have vdu : f∣v-u:=split_congr f a q k
  have uvd : f∣u-v:=by rw [show u-v=-(v-u) by ring]; exact dvd_neg.mpr vdu
  have fw : EuclideanDomain.gcd u f∣EuclideanDomain.gcd v f:=by
    apply EuclideanDomain.dvd_gcd _ (EuclideanDomain.gcd_dvd_right ..)
    rw [show v=(v-u)+u by ring]
    exact dvd_add ((EuclideanDomain.gcd_dvd_right u f).trans vdu) (EuclideanDomain.gcd_dvd_left ..)
  have bw : EuclideanDomain.gcd v f∣EuclideanDomain.gcd u f:=by
    apply EuclideanDomain.dvd_gcd _ (EuclideanDomain.gcd_dvd_right ..)
    rw [show u=(u-v)+v by ring]
    exact dvd_add ((EuclideanDomain.gcd_dvd_right v f).trans uvd) (EuclideanDomain.gcd_dvd_left ..)
  have form (p : F[X]) : normalize p=p*C p.leadingCoeff⁻¹ := by
    by_cases h : p=0
    · simp [h]
    · rw [normalize_apply,Polynomial.coe_normUnit_of_ne_zero h]
  exact (by simpa only [form] using normalize_eq_normalize fw bw :
    EuclideanDomain.gcd u f*C (EuclideanDomain.gcd u f).leadingCoeff⁻¹ =
    EuclideanDomain.gcd v f*C (EuclideanDomain.gcd v f).leadingCoeff⁻¹)

def oddSteps (q k : ℕ) := 2*(oddExponent q k).size+1

theorem trial_charge (q k d : ℕ) (hq : 3≤q) (hk : 0<k) (hd : 0<d) :
    traceTrialBudget d (oddSteps q k)+d≤141*d^2*(k*q.size) := by
  have hq' : 0<q.size:=by
    have := Nat.lt_size_self q; by_contra! eq; rw [Nat.eq_zero_of_le_zero eq,pow_zero] at this; omega
  have pos:=Nat.mul_pos hk hq'
  have le:=exponent_size q k hk
  have factors : oddSteps q k≤3*(k*q.size):=by unfold oddSteps; omega
  have h:=EDFMachine.traceTrialBudget_counted_le d (oddSteps q k) hd (by unfold oddSteps; omega)
  exact h.trans ((Nat.mul_le_mul_left (47*d^2) factors).trans_eq (by ring))

attribute [local irreducible] run in
/-- The whole odd-characteristic split from the drawn polynomial through
Euler powering, the gcd and the exact quotient. The result is in the same
physical factor-pair layout used by EDF's agenda. -/
theorem odd_trial_run [DecidableEq F] (code : Program) (input : Input F)
    (t e ret d q k : ℕ) (f a : F[X])
    (fetch : ∀ j<324,code[e+j]?=(oddTrialCode e ret)[j]?)
    (pc : (run code input t).pc=e) (liv : (run code input t).status=.running)
    (rq : (run code input t).naturals 202=q) (rk : (run code input t).naturals 201=k)
    (ports : TracePorts (run code input t) d) (mem : TraceMemory (run code input t) d f a 0)
    (hm : f.Monic) (deg : f.natDegree=d) (hd : 0<d) (small : a.natDegree<d) (q3 : 3≤q) (hk : 0<k) :
    ∃ n, TraceTrialResult (run code input t) (run code input (t+n)) ret d (oddSteps q k) f
      (monicGCD (a^oddExponent q k-1) f) := by
  have f1 (j : ℕ) (hj : j<191) : code[e+j]?=(oddPowerCode e)[j]? := by
    rw [fetch j (by omega),oddTrialCode,List.append_assoc,List.getElem?_append_left (by rwa [oddPower_length])]
  have f2 (j : ℕ) (hj : j<93) : code[(e+191)+j]?=(traceGcdCode (e+191))[j]? := by
    rw [Nat.add_assoc,fetch (191+j) (by omega),oddTrialCode,List.append_assoc,
      List.getElem?_append_right (by rw [oddPower_length];omega),oddPower_length,Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rwa [EDFMachine.traceGcdCode_length])]
  have f3 (j : ℕ) (hj : j<40) : code[(e+284)+j]?=(traceDivideCode (e+284) ret)[j]? := by
    have le : (oddPowerCode e++traceGcdCode (e+191)).length=284:=by
      simp [oddPower_length,EDFMachine.traceGcdCode_length]
    rw [Nat.add_assoc,fetch (284+j) (by omega),oddTrialCode,List.getElem?_append_right (by omega),le,Nat.add_sub_cancel_left]
  obtain ⟨u,po⟩:=odd_power_run code input t e d q k f a f1 pc liv rq rk ports mem hm deg hd small q3 hk
  let v:=splitResidue f a q k
  let t1:=t+u
  let s1:=run code input t1
  obtain ⟨j,gcd⟩:=traceGcd_correct code input t1 (e+191) d f v f2 po.pc po.live po.ports po.modulus po.split hm deg hd (split_small f a d q k hm deg hd)
  let t2:=t1+j
  let s2:=run code input t2
  have p2 : TracePorts s2 d:=po.ports.congr (fun j hj ↦ gcd.nats j (by simp at hj;omega))
  have div:=traceDivide_correct code input t2 (e+284) ret d f v f3 (gcd.pc.trans (by omega)) gcd.live p2
    gcd.gcdWidth gcd.gcdCoefficients gcd.gcdFits gcd.saved hm deg
  let h:=monicGCD v f
  let b:=h.natDegree
  let divFuel:=DistinctDegree.normalizePackedFuel (b+1)+13+DistinctDegree.Quotient.quotientFuel b (d+1)
  let last:=run code input (t2+divFuel)
  have bound : b≤d:=(natDegree_le_of_dvd (traceSplit_normalizes v f hm.ne_zero).2.2 hm.ne_zero).trans_eq deg
  have out : TraceTrialResult (run code input t) last ret d (oddSteps q k) f h := by
    refine ⟨div.pc,div.live,div.leftMono,div.rightMono,div.product,div.leftDegree,div.rightDegree,
      div.leftCoefficients,div.rightCoefficients,?_,?_,?_,?_⟩
    · rw [div.charge]
      have a1:=po.cost
      have a2:=gcd.charge
      dsimp only [s1,s2,t1,t2] at a1 a2
      have costPower : (oddExponent q k).size*(8*d*d)+1≤oddSteps q k*(4*d*d+d) := by
        have one : 1≤d*d:=Nat.mul_pos hd hd
        unfold oddSteps; nlinarith [Nat.zero_le ((oddExponent q k).size*d)]
      have subcost : 2*b*(d+1-b)≤2*d*(d+1):=Nat.mul_le_mul (Nat.mul_le_mul_left 2 bound) (Nat.sub_le ..)
      unfold traceTrialBudget
      change (run code input (t+u+j)).fieldOps+(b+1)+2*b*(d+1-b)≤_
      change b≤d at bound
      omega
    · exact div.space.trans (max_le (gcd.space.trans (max_le (po.room.trans (max_le_max_left _ (by omega))) (by omega))) (le_max_right ..))
    · intro j hj
      exact (div.nats j (by omega) (by omega)).trans ((gcd.nats j (by omega)).trans (po.regs j hj))
    · intro x hx
      exact (div.frame x hx).trans ((gcd.frame x (by omega)).trans (po.fields x (by omega)))
  refine ⟨u+j+divFuel,?_⟩
  rw [show t+(u+j+divFuel)=t2+divFuel by dsimp [t2,t1];omega,←odd_monicGCD f a q k]
  exact out
end ANTLocal.Ch20.CantorZassenhaus
