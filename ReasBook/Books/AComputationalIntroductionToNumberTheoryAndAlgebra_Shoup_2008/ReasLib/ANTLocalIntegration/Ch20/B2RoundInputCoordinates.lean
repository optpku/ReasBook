/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2RoundTypes

@[expose] public section
open scoped Classical
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

namespace ANTLocal.Ch20.Berlekamp

/-- The public B2 input has the cardinality/rank/factor-count prefix followed
by the dense lengths, in the same order as the polynomial list. -/
theorem b2RoundInput_naturals {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X]) :
    (b2RoundInput f g c H).naturals =
      [Fintype.card F, r, H.card] ++
        (f :: List.ofFn g ++ H.toList).map (fun p ↦ p.natDegree + 1) := rfl

/-- The field tape is the coefficient vector followed by concatenated dense
coefficient lists; no commitment to `Finset.toList` ordering is needed. -/
theorem b2RoundInput_fields {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X]) :
    (b2RoundInput f g c H).fields = List.ofFn c ++
      ((f :: List.ofFn g ++ H.toList).map polynomialCoefficients).flatten := rfl

theorem b2RoundInput_naturals_length {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X]) :
    (b2RoundInput f g c H).naturals.length = 4 + r + H.card := by
  simp [b2RoundInput_naturals, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem b2RoundInput_fields_length {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X]) :
    (b2RoundInput f g c H).fields.length = r +
      ((f :: List.ofFn g ++ H.toList).map polynomialCoefficients).flatten.length := by
  simp [b2RoundInput_fields]

/-- Reading an initialized register is exact whenever the address is in the
corresponding source list. -/
theorem original_nat_getElem {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X])
    (i : ℕ) (hi : i < (b2RoundInput f g c H).naturals.length) :
    (initial (b2RoundInput f g c H)).naturals i =
      (b2RoundInput f g c H).naturals[i] := by
  simp [initial, hi]

theorem original_field_getElem {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X])
    (i : ℕ) (hi : i < (b2RoundInput f g c H).fields.length) :
    (initial (b2RoundInput f g c H)).fields i =
      (b2RoundInput f g c H).fields[i] := by
  simp [initial, hi]

theorem original_card {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X]) :
    (initial (b2RoundInput f g c H)).naturals 0 = Fintype.card F := by
  simp [initial, b2RoundInput, polynomialInput]

theorem original_rank {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X]) :
    (initial (b2RoundInput f g c H)).naturals 1 = r := by
  simp [initial, b2RoundInput, polynomialInput]

theorem original_factorCount {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X]) :
    (initial (b2RoundInput f g c H)).naturals 2 = H.card := by
  simp [initial, b2RoundInput, polynomialInput]

theorem original_modulus_length {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X]) :
    (initial (b2RoundInput f g c H)).naturals 3 = f.natDegree + 1 := by
  simp [initial, b2RoundInput, polynomialInput]

theorem original_basis_length {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X])
    (i : ℕ) (hi : i < r) :
    (initial (b2RoundInput f g c H)).naturals (4 + i) =
      (g ⟨i, hi⟩).natDegree + 1 := by
  rw [show 4 + i = i + 4 by omega]
  simp [initial, b2RoundInput_naturals, List.getElem?_append_left, hi]

theorem original_sample_coeff {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X])
    (i : ℕ) (hi : i < r) :
    (initial (b2RoundInput f g c H)).fields i = c ⟨i, hi⟩ := by
  simp [initial, b2RoundInput_fields, List.getElem?_append_left, hi]

/-- Offset and index formula for the first polynomial's coefficients. -/
theorem original_modulus_coeff {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X])
    (i : ℕ) (hi : i < f.natDegree + 1) :
    (initial (b2RoundInput f g c H)).fields (r + i) = f.coeff i := by
  simp only [initial,b2RoundInput_fields]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left]
  change ((polynomialCoefficients f ++
    ((List.ofFn g ++ H.toList).map polynomialCoefficients).flatten)[i]?).getD 0 = _
  rw [List.getElem?_append_left (by simpa [polynomialCoefficients] using hi)]
  simp only [polynomialCoefficients,List.getElem?_ofFn,dif_pos hi,Option.getD_some]

end ANTLocal.Ch20.Berlekamp
