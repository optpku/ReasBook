/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

@[expose] public section

namespace ANTLocal.IntRAM

private theorem getD_before {A : Type} (a b : List A) (i : ℕ) (d : A)
    (h : i < a.length) : (a ++ b).getD i d = a.getD i d := by
  change (a ++ b)[i]?.getD d = a[i]?.getD d
  rw [List.getElem?_append_left h]

private theorem getD_prefix_add {A : Type} (a b : List A) (i : ℕ) (d : A) :
    (a ++ b).getD (a.length + i) d = b.getD i d := by
  change (a ++ b)[a.length+i]?.getD d = b[i]?.getD d
  rw [List.getElem?_append_right (by omega)]
  simp

theorem binaryDigits_length_eq_bitLength (n : ℤ) :
    (binaryDigits n.natAbs).length = bitLength n := by
  by_cases h : n.natAbs = 0
  · simp [binaryDigits, bitLength, h]
  · simp only [binaryDigits, if_neg h, bitLength]
    simp only [Nat.digits_two_eq_bits, List.length_map, Nat.size_eq_bits_len]
    exact (max_eq_right (Nat.size_pos.mpr (Nat.pos_of_ne_zero h))).symm

theorem ofNat_binaryDigits_mem {n d : ℕ} (hd : d ∈ binaryDigits n) :
    (d : ℤ) = 0 ∨ (d : ℤ) = 1 := by
  have hlt : d < 2 := by
    unfold binaryDigits at hd
    split_ifs at hd with h
    · simp at hd
      omega
    · exact Nat.digits_lt_base (by omega) hd
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl <;> simp

theorem serialize_pair (a b : ℤ) :
    serialize [a, b] =
      [2, if a < 0 then 1 else 0, ((binaryDigits a.natAbs).length : ℤ)] ++
        (binaryDigits a.natAbs).map Int.ofNat ++
        [if b < 0 then 1 else 0, ((binaryDigits b.natAbs).length : ℤ)] ++
        (binaryDigits b.natAbs).map Int.ofNat := by
  simp [serialize, serializeInteger, List.append_assoc]

theorem inputMemory_pair_count (a b : ℤ) : inputMemory [a, b] 0 = 2 := by
  rfl

theorem inputMemory_pair_a_sign (a b : ℤ) :
    inputMemory [a, b] 1 = if a < 0 then 1 else 0 := by
  rfl

theorem inputMemory_pair_a_length (a b : ℤ) :
    inputMemory [a, b] 2 = ((binaryDigits a.natAbs).length : ℤ) := by
  rfl

theorem inputMemory_pair_a_bitLength (a b : ℤ) :
    inputMemory [a, b] 2 = (bitLength a : ℤ) := by
  rw [inputMemory_pair_a_length, binaryDigits_length_eq_bitLength]

/-- The second operand begins after the three leading cells and the first operand's digits. -/
theorem inputMemory_pair_second (a b : ℤ) (i : ℕ) :
    inputMemory [a, b] (3 + (binaryDigits a.natAbs).length + i) =
      (serializeInteger b).getD i 0 := by
  let headData : List ℤ :=
    [2, if a < 0 then 1 else 0, ((binaryDigits a.natAbs).length : ℤ)] ++
      (binaryDigits a.natAbs).map Int.ofNat
  have hform : serialize [a, b] = headData ++ serializeInteger b := by
    simp [headData, serialize_pair, serializeInteger, List.append_assoc]
  have hlen : headData.length = 3 + (binaryDigits a.natAbs).length := by
    simp [headData]; omega
  unfold inputMemory
  rw [hform, ← hlen, getD_prefix_add]

theorem inputMemory_pair_b_sign (a b : ℤ) :
    inputMemory [a,b] (3 + (binaryDigits a.natAbs).length) =
      if b < 0 then 1 else 0 := by
  simpa [serializeInteger] using inputMemory_pair_second a b 0

theorem inputMemory_pair_b_length (a b : ℤ) :
    inputMemory [a,b] (4 + (binaryDigits a.natAbs).length) =
      (bitLength b : ℤ) := by
  simpa [serializeInteger, binaryDigits_length_eq_bitLength] using
    (show inputMemory [a,b] (4 + (binaryDigits a.natAbs).length) =
        (serializeInteger b).getD 1 0 by
      rw [show 4 + (binaryDigits a.natAbs).length = 3 + (binaryDigits a.natAbs).length + 1 by omega]
      exact inputMemory_pair_second a b 1)

private theorem getD_digit (a : ℤ) (i : ℕ) (hi : i < (binaryDigits a.natAbs).length) :
    ((binaryDigits a.natAbs).map Int.ofNat).getD i 0 = Int.ofNat (binaryDigits a.natAbs)[i] := by
  change (((binaryDigits a.natAbs).map Int.ofNat)[i]?).getD 0 = _
  simp [hi]

theorem inputMemory_pair_digit_a (a b : ℤ) (i : ℕ)
    (hi : i < (binaryDigits a.natAbs).length) :
    inputMemory [a,b] (3+i) = Int.ofNat (binaryDigits a.natAbs)[i] := by
  let head : List ℤ :=
    [2, if a < 0 then 1 else 0, ((binaryDigits a.natAbs).length : ℤ)]
  let tail := [if b < 0 then (1 : ℤ) else 0, ((binaryDigits b.natAbs).length : ℤ)] ++
    (binaryDigits b.natAbs).map Int.ofNat
  have hform : serialize [a,b] = head ++ ((binaryDigits a.natAbs).map Int.ofNat ++ tail) := by
    rw [serialize_pair]
    simp only [head,tail,List.append_assoc]
  unfold inputMemory
  rw [hform, show 3+i = head.length+i by rfl]
  rw [getD_prefix_add, getD_before _ _ _ _ (by simpa using hi)]
  exact getD_digit a i hi

theorem inputMemory_pair_digit_b (a b : ℤ) (i : ℕ)
    (hi : i < (binaryDigits b.natAbs).length) :
    inputMemory [a,b] (5+(binaryDigits a.natAbs).length+i) = Int.ofNat (binaryDigits b.natAbs)[i] := by
  rw [show 5+(binaryDigits a.natAbs).length+i = 3+(binaryDigits a.natAbs).length+(2+i) by omega,
    inputMemory_pair_second]
  let head : List ℤ := [if b < 0 then 1 else 0, ((binaryDigits b.natAbs).length : ℤ)]
  change (head ++ (binaryDigits b.natAbs).map Int.ofNat).getD (head.length+i) 0 = _
  rw [getD_prefix_add]
  exact getD_digit b i hi

theorem inputMemory_pair_digit_a_zero_or_one (a b : ℤ) (i : ℕ)
    (hi : i < (binaryDigits a.natAbs).length) :
    inputMemory [a,b] (3+i) = 0 ∨ inputMemory [a,b] (3+i) = 1 := by
  rw [inputMemory_pair_digit_a a b i hi]
  exact ofNat_binaryDigits_mem (List.getElem_mem hi)

theorem inputMemory_pair_digit_b_zero_or_one (a b : ℤ) (i : ℕ)
    (hi : i < (binaryDigits b.natAbs).length) :
    inputMemory [a,b] (5+(binaryDigits a.natAbs).length+i) = 0 ∨
      inputMemory [a,b] (5+(binaryDigits a.natAbs).length+i) = 1 := by
  rw [inputMemory_pair_digit_b a b i hi]
  exact ofNat_binaryDigits_mem (List.getElem_mem hi)

end ANTLocal.IntRAM
