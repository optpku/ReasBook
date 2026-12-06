/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRowElimination
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open scoped BigOperators

/-- Only the valuation columns and the two sampled exponents are stored
on the machine. The mathematical transformation row is recoverable from
the same pivot sequence and need not occupy any physical registers. -/
def column {K:Type*} [Field K] {n d:ℕ} (s:Rows K n d) (v:Fin n→K) (i:Fin n) : K :=
  ∑h,s.witness i h*v h

theorem initial_column {K:Type*} [Field K] {n d:ℕ}
    (A:Fin n→Fin d→K) (v:Fin n→K) (i:Fin n) : column (initial A) v i=v i := by
  classical
  simp [column,initial,ite_mul]

theorem clear_column {K:Type*} [Field K] [DecidableEq K] {n d:ℕ}
    (s:Rows K n d) (j:Fin d) (p:Fin n) (v:Fin n→K) (i:Fin n) :
    column (clear s j p) v i = if i∈s.free.erase p then
      s.value p j*column s v i-s.value i j*column s v p else column s v i := by
  classical
  by_cases h:i∈s.free.erase p
  · simp only [column,clear,if_pos h,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]
  · simp only [column,clear,if_neg h]

def payload {K:Type*} [Field K] {n d:ℕ} (s:Rows K n d) (u v:Fin n→K) (i:Fin n) (j:ℕ) : K :=
  if hc:j<d then s.value i ⟨j,hc⟩ else if j=d then column s u i else column s v i

theorem initial_payload {K:Type*} [Field K] {n d:ℕ}
    (A:Fin n→Fin d→K) (u v:Fin n→K) (i:Fin n) (j:ℕ):
    payload (initial A) u v i j=if h:j<d then A i ⟨j,h⟩ else if j=d then u i else v i := by
  unfold payload
  split <;> simp [initial,column,ite_mul]

theorem clear_payload {K:Type*} [Field K] [DecidableEq K] {n d:ℕ}
    (s:Rows K n d) (u v:Fin n→K) (j:Fin d) (p i:Fin n) (b:ℕ) :
    payload (clear s j p) u v i b = if i∈s.free.erase p then
        s.value p j*payload s u v i b-s.value i j*payload s u v p b else payload s u v i b := by
  by_cases val:b<d
  · simp only [payload,dif_pos val]
    rfl
  · simp only [payload,dif_neg val]
    by_cases e:b=d
    · simp only [if_pos e,clear_column]
    · simp only [if_neg e,clear_column]

end ANTLocal.Ch15.SEDLElim
