/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLCoordinate
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRowElimination
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLUnits
open ANTLocal.SmoothRelations
open scoped BigOperators

/-- The weighted sum of projected relation rows cancels because the
witness is in the left kernel of the actual integer exponent table. -/
theorem weighted_balance {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    (c r s : I→K) (factor : I→J→K) (logp : J→K) (x : K)
    (row : ∀ i, r i+s i*x=∑j,factor i j*logp j)
    (kernel : ∀ j, ∑i,c i*factor i j=0) :
    (∑i,c i*r i)+(∑i,c i*s i)*x=0 := by
  calc
    _ = ∑i,c i*(r i+s i*x) := by simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]
    _ = ∑i,∑j,(c i*factor i j)*logp j := by simp only [row,Finset.mul_sum,mul_assoc]
    _ = ∑j,(∑i,c i*factor i j)*logp j := by rw [Finset.sum_comm];simp only [Finset.sum_mul]
    _ = 0 := by simp [kernel]

theorem factor_projection {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (γ α:(ZMod p)ˣ) (ord:orderOf γ=q) (hq:q∣p-1) (uniq:¬q^2∣p-1)
    (J:Type*) [Fintype J] (primes:J→(ZMod p)ˣ) (e:J→ℕ) (t:Trial p q)
    (factor : candidate γ α t=∏ j,primes j^(e j)) :
    t.1+t.2.1*(unitProjection γ ord hq uniq α).toAdd =
      ∑j,(e j:ZMod q)*(unitProjection γ ord hq uniq (primes j)).toAdd := by
  rw [←proj_trial γ ord hq uniq α t, factor,map_prod]
  simp only [map_pow,toAdd_prod,toAdd_pow,nsmul_eq_mul]

/-- Applied to a completed smooth-relation table, use the same row chosen
by pivot search for both exponent sums. A nonzero denominator yields the
source's discrete logarithm; the check also handles alpha equal to one. -/
theorem kernel_log_output {p q n d:ℕ} [Fact p.Prime] [Fact q.Prime] (dim:d<n)
    (γ α:(ZMod p)ˣ) (ord:orderOf γ=q) (hq:q∣p-1) (uniq:¬q^2∣p-1) (member:α∈Subgroup.zpowers γ)
    (trials:Fin n→Trial p q) (primes:Fin d→(ZMod p)ˣ) (exps:Fin n→Fin d→ℕ)
    (factors:∀i,candidate γ α (trials i)=∏j,primes j^(exps i j)) :
    let A:=fun i j=>(exps i j:ZMod q)
    let z:=SEDLElim.sweep (SEDLElim.initial A) (List.finRange d)
    ∃ i∈z.free, (∀ h∈z.free,i≤h) ∧ z.witness i i≠0 ∧
      let U:=∑h,z.witness i h*(trials h).1
      let V:=∑h,z.witness i h*(trials h).2.1
      V≠0 → DLSuccess γ α q [1,((-U/V).val:ℤ)] := by
  let A:=fun i j=>(exps i j:ZMod q)
  let z:=SEDLElim.sweep (SEDLElim.initial A) (List.finRange d)
  obtain ⟨i,free,nz,rel,minimal⟩:=SEDLElim.kernel (A:=A) dim
  refine ⟨i,free,minimal,nz,?_⟩
  intro U V nonzero
  apply log_output γ ord hq uniq α member _ _ nonzero
  exact weighted_balance (z.witness i) _ _ A (fun j=>(unitProjection γ ord hq uniq (primes j)).toAdd) _
    (fun i=>factor_projection γ α ord hq uniq _ _ (exps i) (trials i) (factors i)) rel
end ANTLocal.Ch15.SEDLUnits
end
