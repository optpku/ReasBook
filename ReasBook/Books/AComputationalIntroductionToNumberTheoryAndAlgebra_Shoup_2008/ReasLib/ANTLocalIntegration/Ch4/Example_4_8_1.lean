/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_8_1

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.OfFn

/-! # Example 4 8 1: source-faithful local Statement stage.
Any conjectural or cost-model premises are explicit; proofs may remain sorry. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

def corruptions {k : ℕ} (n : Fin k → ℕ) (received : Fin k → ℕ) (a : ℕ) : ℕ :=
  (Finset.univ.filter (fun i ↦ received i ≠ a % n i)).card

def boundedCRTDecoder {k : ℕ} (n : Fin k → ℕ) (M ell : ℕ) (received : Fin k → ℕ) : Option ℕ :=
  (List.range (M + 1)).find? (fun a ↦ decide (corruptions n received a ≤ ell))

/-- The integer residue encoding is an actual error-correcting code. The
finite search decoder witnesses recoverability; the source's faster EEA decoder
is treated in its separate algorithm item. -/
theorem integer_residue_code_corrects {k : ℕ} (n : Fin k → ℕ) (M ell P : ℕ)
    (hn : ∀ i, 0 < n i) (hcop : Pairwise (fun i j ↦ Nat.Coprime (n i) (n j)))
    (hP : ∀ S : Finset (Fin k), S.card ≤ ell → (∏ i ∈ S, n i) ≤ P)
    (hsize : 2 * M * P ^ 2 < ∏ i, n i) (received : Fin k → ℕ)
    (a : ℕ) (ha : a ≤ M) (herr : corruptions n received a ≤ ell) :
    boundedCRTDecoder n M ell received = some a := by sorry

/-- The precise analogy is reduction to residue rings: integer residue
coordinates and polynomial evaluation coordinates. No invented map sending
integer residues to Reed–Solomon coordinates is imposed. -/
theorem reduction_code_coordinate_models {k : ℕ} (n : Fin k → ℕ)
    {F : Type*} [Field F] (x : Fin k → F) (a : ℤ) (f : Polynomial F) :
    (∀ i, (Int.castRingHom (ZMod (n i))) a = (a : ZMod (n i))) ∧
      (∀ i, Polynomial.evalRingHom (x i) f = f.eval (x i)) := by sorry

/-- Both dictionaries arise from actual CRT quotient-ring isomorphisms. -/
theorem reduction_code_crt_models {k : ℕ} (n : Fin k → ℕ)
    (hn : ∀ i, 0 < n i) (hcop : Pairwise (fun i j ↦ Nat.Coprime (n i) (n j)))
    {F : Type*} [Field F] (x : Fin k → F) (hx : Function.Injective x) :
    Nonempty (ZMod (∏ i, n i) ≃+* (∀ i, ZMod (n i))) ∧
      Nonempty ((Polynomial F ⧸ Ideal.span {∏ i, (Polynomial.X - Polynomial.C (x i))}) ≃+*
        (Fin k → F)) := by sorry


/-- The source's efficient decoder corrects the bounded residue-code errors. -/
theorem integer_residue_code_source_decoder {k : ℕ} (n received : Fin k → ℕ)
    (M ell P a : ℕ) (hn : ∀ i, 1 < n i)
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (n i) (n j)))
    (hP : CRTWithErrors.IsProductBound n ell P) (hsize : 2 * M * P ^ 2 < ∏ i, n i)
    (ha : a ≤ M) (herr : corruptions n received a ≤ ell) :
    sourceCRTDecode n received M P = some (a : ℤ) := by
  sorry

end ANT.Ch4

end
