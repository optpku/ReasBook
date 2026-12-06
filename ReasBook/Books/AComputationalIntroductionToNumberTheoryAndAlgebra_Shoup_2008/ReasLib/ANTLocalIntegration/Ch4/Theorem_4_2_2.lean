/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring

/-! # Theorem 4 2 2: faithful source Euclid trace and bit-RAM contract. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM ANTLocal

namespace ANT.Ch4

private theorem trace_cons_of_pos (A B : ℕ) (h : 0 < B) :
    Euclid.trace A B =
      ⟨A, 1, 0⟩ :: (Euclid.trace B (A % B)).map
        (fun row : Euclid.Row ↦ ⟨row.r, row.t, row.s - (A / B : ℕ) * row.t⟩) := by
  rw [Euclid.trace]
  simp only [ne_of_gt h, reduceDIte]

/-- Every row of the source recurrence retains bounded coefficients, including
the final row with remainder zero. -/
theorem euclid_trace_row_bounds (A B : ℕ) (hBA : B ≤ A) (row : Euclid.Row)
    (hrow : row ∈ Euclid.trace A B) :
    row.r ≤ A ∧ row.s.natAbs ≤ max 1 B ∧ row.t.natAbs ≤ max 1 A := by
  induction B using Nat.strong_induction_on generalizing A row with
  | h B ih =>
    by_cases hb : B = 0
    · subst B
      rw [Euclid.trace] at hrow
      simp only [reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl <;> simp
    · have hbpos : 0 < B := Nat.pos_of_ne_zero hb
      rw [trace_cons_of_pos A B hbpos] at hrow
      simp only [List.mem_cons, List.mem_map] at hrow
      rcases hrow with rfl | ⟨y,hy,rfl⟩
      · simp
      · by_cases hR : A % B = 0
        · rw [hR, Euclid.trace] at hy
          simp only [reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · simp [hBA]
          · simp only [Int.natAbs_one, mul_one, zero_sub, Int.natAbs_neg,
              Int.natAbs_natCast]
            exact ⟨Nat.zero_le _, Nat.le_max_left _ _,
              (Nat.div_le_self A B).trans (Nat.le_max_right _ _)⟩
        · have hmod : A % B < B := Nat.mod_lt _ hbpos
          obtain ⟨hr, hs, ht⟩ := ih (A % B) hmod (A := B) (row := y) hmod.le hy
          rw [max_eq_right (show 1 ≤ A % B from Nat.pos_of_ne_zero hR)] at hs
          rw [max_eq_right (show 1 ≤ B from hbpos)] at ht
          refine ⟨hr.trans hBA, ht.trans (Nat.le_max_right _ _), ?_⟩
          calc
            (y.s - (A / B : ℕ) * y.t).natAbs
                ≤ y.s.natAbs + ((A / B : ℕ) * y.t : ℤ).natAbs := Int.natAbs_sub_le ..
            _ = y.s.natAbs + (A / B) * y.t.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
            _ ≤ A % B + (A / B) * B :=
              Nat.add_le_add hs (Nat.mul_le_mul_left _ ht)
            _ = A := by rw [Nat.mul_comm, Nat.mod_add_div]
            _ ≤ max 1 A := Nat.le_max_right _ _

private theorem mod_size_strict (A B : ℕ) (hA : 0 < A) (hB : 0 < B) (hBA : B ≤ A) :
    (A % B).size < A.size := by
  by_cases hR : A % B = 0
  · simpa [hR] using Nat.size_pos.mpr hA
  have hQ := Nat.div_pos hBA hB
  have hprod := Nat.le_mul_of_pos_right B hQ
  have hrem := Nat.mod_lt A hB
  have heq := Nat.mod_add_div A B
  have hhalf : 2 * (A % B) ≤ A := by omega
  have hrsize : 0 < (A % B).size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hR)
  have hpow : 2 ^ ((A % B).size - 1) ≤ A % B :=
    Nat.lt_size.mp (by omega)
  have hx : 2 ^ (A % B).size ≤ A := by
    calc
      _ = 2 ^ ((A % B).size - 1) * 2 := by
        rw [← pow_succ]
        congr 1
        omega
      _ ≤ (A % B) * 2 := Nat.mul_le_mul_right 2 hpow
      _ ≤ A := by omega
  exact Nat.lt_size.mpr hx

/-- Two Euclidean steps decrease the input bit count by at least one. -/
theorem euclid_trace_length_le (A B : ℕ) (hBA : B ≤ A) :
    (Euclid.trace A B).length ≤ 2 * B.size + 3 := by
  induction B using Nat.strong_induction_on generalizing A with
  | h B ih =>
    by_cases hb : B = 0
    · simp [hb, Euclid.trace]
    · have hbpos := Nat.pos_of_ne_zero hb
      rw [trace_cons_of_pos A B hbpos, List.length_cons, List.length_map]
      by_cases hR : A % B = 0
      · rw [hR, Euclid.trace]
        simp
      · have hRpos := Nat.pos_of_ne_zero hR
        have hRB := Nat.mod_lt A hbpos
        have hTlt : B % (A % B) < B := (Nat.mod_lt _ hRpos).trans hRB
        have hsize := mod_size_strict B (A % B) hbpos hRpos hRB.le
        have hlen := ih (B % (A % B)) hTlt (A % B) (Nat.mod_lt _ hRpos).le
        rw [trace_cons_of_pos B (A % B) hRpos, List.length_cons, List.length_map]
        omega

private theorem serialized_integer_length (z : ℤ) :
    (serializeInteger z).length = bitLength z + 2 := by
  unfold serializeInteger bitLength
  simp only [List.length_cons, List.length_map]
  by_cases h : z.natAbs = 0
  · simp [binaryDigits,h]
  · have hp : 0 < z.natAbs := Nat.pos_of_ne_zero h
    have hs : 1 ≤ z.natAbs.size := Nat.size_pos.mpr hp
    have hlen : (Nat.digits 2 z.natAbs).length = z.natAbs.size := by
      rw [Nat.digits_two_eq_bits, List.length_map, Nat.size_eq_bits_len]
    simp only [binaryDigits, h, if_false, hlen, max_eq_right hs]

private theorem bitLength_le_from_abs (z : ℤ) (A : ℕ) (hz : z.natAbs ≤ max 1 A) :
    bitLength z ≤ bitLength (A : ℤ) := by
  rw [bitLength, bitLength, Int.natAbs_natCast]
  by_cases h : A = 0
  · subst A
    have hz1 : z.natAbs ≤ 1 := by simpa using hz
    exact max_le (Nat.le_max_left _ _) ((Nat.size_le_size hz1).trans (by decide))
  · rw [max_eq_right (Nat.pos_of_ne_zero h)] at hz
    exact max_le_max le_rfl (Nat.size_le_size hz)

/-- Length of the actual EEA output encoding, including its list header and
the sign and length fields of every remainder and coefficient. -/
theorem extended_euclid_trace_serialized_length_le (A B : ℕ) (hBA : B ≤ A) :
    (serialize (Euclid.triples A B)).length ≤ 46 * bitLength (A : ℤ) * bitLength (B : ℤ) := by
  let L := bitLength (A : ℤ)
  let M := bitLength (B : ℤ)
  have hL : 1 ≤ L := Nat.le_max_left _ _
  have hM : 1 ≤ M := Nat.le_max_left _ _
  have hrow (z : ℤ) (hz : z ∈ Euclid.triples A B) : bitLength z ≤ L := by
    unfold Euclid.triples at hz
    obtain ⟨row, ht, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨hr, hs, hcoef⟩ := euclid_trace_row_bounds A B hBA row ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    apply bitLength_le_from_abs
    rcases hz with rfl | rfl | rfl
    · exact (by simpa only [Int.natAbs_natCast] using hr.trans (Nat.le_max_right 1 A))
    · exact hs.trans (max_le_max le_rfl hBA)
    · exact hcoef
  have intCount : (Euclid.triples A B).length = 3 * (Euclid.trace A B).length := by
    unfold Euclid.triples
    induction Euclid.trace A B with
    | nil => simp
    | cons row rows ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      simp only [List.length_cons, List.length_nil]
      omega
  have hflat (xs : List ℤ) (h : ∀ z ∈ xs, bitLength z ≤ L) :
      (xs.flatMap serializeInteger).length ≤ (L + 2) * xs.length := by
    induction xs with
    | nil => simp
    | cons z zs ih =>
      rw [List.flatMap_cons, List.length_append, serialized_integer_length,
        List.length_cons, Nat.mul_succ]
      have hz := h z (List.mem_cons_self ..)
      have hzs := ih fun v hv ↦ h v (List.mem_cons_of_mem z hv)
      omega
  have ht : (Euclid.trace A B).length ≤ 5 * M := by
    have h := euclid_trace_length_le A B hBA
    have hsize : B.size ≤ M := by
      unfold M bitLength
      rw [Int.natAbs_natCast]
      exact Nat.le_max_right _ _
    omega
  have hx := hflat (Euclid.triples A B) hrow
  have hlem : (L + 2) * (Euclid.triples A B).length ≤ 45 * L * M := by
    rw [intCount]
    calc
      _ ≤ (3 * L) * (3 * (5 * M)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ ht)
      _ = _ := by ring
  have hpos : 1 ≤ L * M := Nat.mul_pos hL hM
  change (serialize (Euclid.triples A B)).length ≤ 46 * L * M
  simp only [serialize,List.length_cons]
  have heq : 46 * L * M = 45 * L * M + L * M := by ring
  omega

end ANT.Ch4

end
