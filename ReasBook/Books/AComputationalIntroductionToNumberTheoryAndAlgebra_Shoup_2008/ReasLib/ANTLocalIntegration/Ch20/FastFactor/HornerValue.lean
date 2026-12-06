/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.BlockedComposition
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor

open Polynomial
open scoped BigOperators

/-- Value of the descending block loop, also accounting for its initial accumulator. -/
noncomputable def descendHorner {F : Type*} [Field F] (f giant : F[X]) (digit : ℕ → F[X])
    (x : F[X]) : ℕ → F[X]
  | 0 => x
  | n + 1 => descendHorner f giant digit ((x * giant) %ₘ f + digit n) n

theorem digit_small {F : Type*} [Field F] (g : F[X]) (powers : ℕ → F[X]) (h d row : ℕ)
    (hd : 0 < d) (small : ∀ i < h, (powers i).natDegree < d) :
    (blockPolynomial g powers h row).natDegree < d := by
  apply lt_of_le_of_lt (b := d - 1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le ..).trans (by have := small i (Finset.mem_range.mp hi); omega)

theorem descendHorner_spec {F : Type*} [Field F] (f giant : F[X]) (digit : ℕ → F[X])
    (x : F[X]) (n : ℕ) (hm : f.Monic) (hd : 0 < f.natDegree)
    (sm : ∀ i, (digit i).natDegree < f.natDegree) (sx : x.natDegree < f.natDegree) :
    (descendHorner f giant digit x n).natDegree < f.natDegree ∧
    AdjoinRoot.mk f (descendHorner f giant digit x n) =
      AdjoinRoot.mk f x * (AdjoinRoot.mk f giant)^n +
      ∑ i ∈ Finset.range n, AdjoinRoot.mk f (digit i) * (AdjoinRoot.mk f giant)^i := by
  induction n generalizing x with
  | zero => simpa [descendHorner] using sx
  | succ n ih =>
    have low := natDegree_modByMonic_lt (x * giant) hm (fun h => by simp [h] at hd)
    have sl := (natDegree_add_le _ _).trans_lt (max_lt low (sm n))
    obtain ⟨deg, value⟩ := ih _ sl
    refine ⟨deg, ?_⟩
    rw [descendHorner, value, map_add, AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _),
      map_mul, Finset.sum_range_succ, pow_succ]
    ring

theorem descendHorner_composition {F : Type*} [Field F] (f g b giant : F[X]) (h n : ℕ)
    (powers : ℕ → F[X]) (hm : f.Monic) (hd : 0 < f.natDegree) (fit : g.natDegree < n*h)
    (small : ∀ i < h, (powers i).natDegree < f.natDegree)
    (baby : ∀ i < h, AdjoinRoot.mk f (powers i) = AdjoinRoot.mk f b ^ i)
    (big : AdjoinRoot.mk f giant = AdjoinRoot.mk f b ^ h) :
    descendHorner f giant (blockPolynomial g powers h) 0 n = (g.comp b) %ₘ f := by
  let ds := blockPolynomial g powers h
  obtain ⟨low, value⟩ := descendHorner_spec f giant ds 0 n hm hd
    (fun row => digit_small g powers h f.natDegree row hd small) (by simpa using hd)
  obtain ⟨_, other⟩ := blockHorner_spec f giant hm ds 0 n
  obtain ⟨_, eq⟩ := blocked_composition f g b giant hm h n fit powers baby big
  have same : AdjoinRoot.mk f (descendHorner f giant ds 0 n) = AdjoinRoot.mk f (g.comp b) := by
    rw [value]
    simp only [map_zero, zero_mul, zero_add]
    simp only [Nat.zero_add] at other
    exact other.symm.trans eq
  have deg : (descendHorner f giant ds 0 n).degree < f.degree :=
    degree_lt_degree low
  exact ((modByMonic_eq_self_iff hm).mpr deg).symm.trans
    (modByMonic_eq_of_dvd_sub hm (AdjoinRoot.mk_eq_mk.mp same))

end ANTLocal.Ch20.FastFactor
end
