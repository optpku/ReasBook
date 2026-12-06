/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_1
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-! Summing the bounds of Exercise 20.9 over the actual degree classes
produced by DDF gives the EDF contribution in Exercise 20.13. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial

private theorem size_le_twice_sqrt (d : ℕ) : d.size ≤ 2*(d.sqrt+1) := by
  apply Nat.size_le.mpr
  let s := d.sqrt+1
  have grows (k : ℕ) : k+1 ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have h := Nat.lt_succ_sqrt d
  have b := Nat.mul_le_mul (show s≤2^s by have := grows s; omega)
    (show s≤2^s by have := grows s; omega)
  change d < 2^(2*s)
  rw [two_mul, pow_add]
  exact h.trans_le b

/-- A degree-k block of total degree d satisfies the cubic allowance,
uniformly in the extension degree k. -/
theorem edf_budget_single (d k bits : ℕ) (hd : 0<d) (hk : k≤d) :
    k.size*d^2*(d.sqrt+1)+d^2*bits ≤ 8*d^3+d^2*bits := by
  have sv := (Nat.size_le_size hk).trans (size_le_twice_sqrt d)
  have bound := Nat.mul_le_mul_right (d^2*(d.sqrt+1)) sv
  have sq := Nat.sqrt_le d
  have s : d.sqrt ≤ d := Nat.sqrt_le_self d
  nlinarith only [bound, Nat.mul_le_mul_right (d^2) sq, Nat.mul_le_mul_right (d^2) s,
    Nat.mul_le_mul_right (d^2) (show 1≤d from hd)]

private theorem class_degrees {F : Type*} [Field F] {f : F[X]} {xs : List (F[X] × ℕ)}
    (D : distinctDegreeDecomposition f xs) :
    (∀ t∈xs, 0<t.1.natDegree ∧ t.2≤t.1.natDegree) ∧
    (xs.map fun t=>t.1.natDegree).sum = f.natDegree := by
  have mon (t) (h : t∈xs) := (D.1 t h).1
  constructor
  · intro t ht
    obtain ⟨hm, nontrivial, _, cert⟩ := D.1 t ht
    have nonunit : ¬ IsUnit t.1 := fun h => nontrivial (hm.isUnit_iff.mp h)
    obtain ⟨a, irr, dvd⟩ := WfDvdMonoid.exists_irreducible_factor nonunit hm.ne_zero
    have le := natDegree_le_of_dvd dvd hm.ne_zero
    exact ⟨lt_of_lt_of_le irr.natDegree_pos le, ((cert a irr).mp dvd).2 ▸ le⟩
  · rw [← D.2.2]
    clear D
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have tail : (xs.map Prod.fst).prod.Monic :=
        List.prod_induction Monic (fun _ _ => Monic.mul) monic_one
          (by intro a ha; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha; exact mon _ (.tail _ ht))
      simp only [List.map_cons, List.sum_cons, List.prod_cons]
      rw [natDegree_mul (mon _ (.head _)).ne_zero tail.ne_zero,
        ih (fun t ht => mon t (.tail _ ht))]

/-- The sum over the labeled DDF output absorbs both the binary trace/norm
merge term and all initial Frobenius powers in the final time bound. -/
theorem edf_agenda_budget {F : Type*} [Field F] {f : F[X]} {xs : List (F[X]×ℕ)}
    (D : distinctDegreeDecomposition f xs) (bits : ℕ) :
    (xs.map fun t=> t.2.size*t.1.natDegree^2*(t.1.natDegree.sqrt+1)+t.1.natDegree^2*bits).sum
      ≤ 8*f.natDegree^3+f.natDegree^2*bits := by
  obtain ⟨sizes, total⟩ := class_degrees D
  rw [←total]
  clear D total
  induction xs with
  | nil => simp
  | cons t xs ih =>
    obtain ⟨hd, hk⟩ := sizes t (.head _)
    have head := edf_budget_single _ _ bits hd hk
    have rest := ih (fun z hz=>sizes z (.tail _ hz))
    simp only [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add head rest).trans (by ring_nf; omega)

end ANTLocal.Ch20.FastFactor
