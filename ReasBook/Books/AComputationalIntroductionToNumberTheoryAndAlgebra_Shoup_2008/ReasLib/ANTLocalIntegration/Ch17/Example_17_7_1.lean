/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Algorithm_17_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldOperationStatements
@[expose] public section

open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch17.ReedSolomon

def encodeAtNodes {F : Type*} [Field F] {k : ℕ}
    (x : Fin k → F) (g : F[X]) : Fin k → F :=
  fun i => g.eval (x i)

theorem encode_at_point {F : Type*} [Field F] {k : ℕ}
    (x : Fin k → F) (g : F[X]) (i : Fin k) :
    encodeAtNodes x g i = g.eval (x i) := rfl

/-- Distinct nodes determine a message of degree less than their number. -/
theorem encode_injective_on_messages {F : Type*} [Field F] {k : ℕ}
    (x : Fin k → F) (hx : Function.Injective x) :
    Function.Injective (fun g : {g : F[X] // g.degree < (k : WithBot ℕ)} =>
      encodeAtNodes x g.val) := by sorry

/-- The actual interpolation and EEA decoder corrects any allowed error pattern. -/
theorem isErrorCorrectingCode {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (x z : Fin k → F) (hx : Function.Injective x) (m errors : ℕ)
    (hsize : m + 2 * errors ≤ k) (g : F[X])
    (hdegree : g.degree < (m : WithBot ℕ)) (herrors : distance x z g ≤ errors) :
    decodeViaEEA x z hx m errors = some g := by
  by_cases hm : 0 < m
  · exact (eea_decoder_spec x z hx m errors hm hsize).1 g ⟨hdegree, herrors⟩
  · sorry

/-- Evaluation encoding and interpolation/EEA decoding use O(k²) field operations. -/
theorem costs_encode_decode_bigO {F : Type*} [Field F] [DecidableEq F] :
    ∃ (encode decode : FieldRAM.Program) (C : ℕ), 0 < C ∧
      (∀ (k : ℕ) (x : Fin k → F) (g : F[X]), 0 < k →
        g.degree < (k : WithBot ℕ) →
        Statements.DeterministicWithin encode
          ⟨[k, g.natDegree + 1], List.ofFn x ++ polynomialCoefficients g⟩
          (fun out => out.naturals = [] ∧ out.fields = List.ofFn (encodeAtNodes x g))
          (C * (k + 1)^2 : ℕ)) ∧
      ∀ (k m errors : ℕ) (x z : Fin k → F) (hx : Function.Injective x),
        0 < k → m + 2 * errors ≤ k →
        Statements.DeterministicWithin decode
          ⟨[k, m, errors], List.ofFn x ++ List.ofFn z⟩
          (fun out => match decodeViaEEA x z hx m errors with
            | none => out.naturals = [0] ∧ out.fields = []
            | some g => out.naturals = [1] ∧ out.fields = polynomialCoefficients g)
          (C * (k + 1)^2 : ℕ) := by sorry
end ANTLocal.Ch17.ReedSolomon
