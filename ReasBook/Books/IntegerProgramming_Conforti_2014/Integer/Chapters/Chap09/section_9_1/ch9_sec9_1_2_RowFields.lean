/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowAccess

/-! Evaluate the selected row and test whether it is nonzero, from the
same emitted fields. Only the component instruction counts are included. -/
namespace FlatnessBits.RowFields
open Polynomial RowAccess

def read (n : ℕ) (xs : Bits) : Option ((Fin n → ℚ) × Bool × ℕ) := do
  let (ys,t) ← row n xs
  let ([nz],u) ← RoutedValues.compute RowNonzero.routine ys | none
  let (v,[],w) ← ReadSystem.many ReducedInput.fraction n ys | none
  return (v,nz,t+u+w)

theorem part {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m) :
    (rationals (A i)).length ≤ (system A b).length := by
  have h := Finset.single_le_sum (f := fun k ↦ (rationals (A k)).length)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  change (rationals (A i)).length ≤ ∑ k, (rationals (A k)).length at h
  simp only [system,List.length_append,flat_length]
  omega

theorem decode {n : ℕ} (v : Fin n → ℚ) : ∃ t,
    ReadSystem.many ReducedInput.fraction n (rationals v) = some (v,[],t) ∧
    t ≤ (rationals v).length * ReducedInput.limit.eval (rationals v).length := by
  have h : PolyReader.Reads ReducedInput.fraction rational ReducedInput.limit := by
    intro q tail
    obtain ⟨t,ht,hb⟩ := ReducedInput.polynomial q tail
    exact ⟨t,ht,hb.trans (Nat.le_mul_of_pos_left _ (by rw [rational_length]; omega))⟩
  simpa only [rationals,List.append_nil] using PolyReader.many_spec h n v []

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m), ∃ t,
    read n (indexed i.val (system A b)) = some (A i,decide (A i ≠ 0),t) ∧
      t ≤ p.eval (system A b).length := by
  obtain ⟨p,hp⟩ := row_spec n
  refine ⟨p+(X+3)+X*ReducedInput.limit,?_⟩
  intro m A b i
  obtain ⟨t,ht,hb⟩ := hp A b i
  obtain ⟨u,hu,_,hc⟩ := BitRoutine.measured (RowNonzero.emits (A i))
  obtain ⟨w,hw,hd⟩ := decode (A i)
  have hl := part A b i
  refine ⟨t+u+w,?_,?_⟩
  · simp only [read,ht,RoutedValues.compute,hu,hw,Option.bind_eq_bind,Option.bind_some]
    rfl
  · simp only [eval_add,eval_mul,eval_X,eval_ofNat]
    exact Nat.add_le_add (Nat.add_le_add hb (hc.trans (Nat.add_le_add_right hl 3)))
      (hd.trans (Nat.mul_le_mul hl (evalMono _ hl)))

end FlatnessBits.RowFields
