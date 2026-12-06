/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_5_1_Setup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_5_3_Representations
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_5_3_Costs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Order.Filter.AtTopBot.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import Mathlib.Data.Fintype.Pi

/-!
# Remark 19.5.3: the standard ways of representing `F` satisfy the §20 model

Source (Shoup, opening of §20 "Algorithms for finite fields"). Having fixed the standing
computation model of §20 in `Remark 19.5.1` — a finite field `F` of characteristic `p` and
cardinality `q = p ^ w` — the remark under this label adds:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 540.





Here `len` is the chapter's integer bit length, mathlib's `Nat.size`.

The remark has two independent mathematical clauses, formalized here as two atomic labeled
declarations:

* clause (1) — the standard representations satisfy the §20 model: mathlib's `ZMod p` (`w = 1`) and
  `AdjoinRoot f = (ZMod p)[X] ⧸ span {f}` for monic irreducible `f` of degree `w` (`w > 1`) are
  finite fields realizing the cardinality model `q = p ^ w`;
* clause (2) — the arithmetic operations in `F` take time `O(len(q)^2)` on a RAM.

The pool of concrete mathematics behind both clauses lives in the imported foundation modules
`Ch19.Remark_19_5_3_Representations` (the two standard-representation cardinality bridges) and
`Ch19.Remark_19_5_3_Costs` (the `Type`-valued cost carrier). The canonical owners reused here are
`ZMod`/`ZMod.instField`, `AdjoinRoot`/`AdjoinRoot.instField`, `Nat.card_zmod`,
`finrank_quotient_span_eq_natDegree`, `Asymptotics.IsBigO`, and `Nat.size`.
-/

public section

open Filter Ch19

namespace Ch19

universe u

variable {p w : ℕ} {F : Type u} [Field F] [Finite F] [CharP F p]

/-- Remark 19.5.3 (1): the "standard" ways of representing `F` satisfy the §20 requirements. For a
prime `p`, the `w = 1` standard representation `ZMod p` is a field of characteristic `p` and
cardinality `p ^ 1`, and for a monic irreducible `f` of degree `w`, the `w > 1` standard
representation `AdjoinRoot f = (ZMod p)[X] ⧸ span {f}` is a field of characteristic `p` and
cardinality `p ^ w`. Both therefore realize the §20 model's cardinality `q = p ^ w`. -/
theorem remark_19_5_3_standard_representations_satisfy (p w : ℕ) (f : Polynomial (ZMod p))
    [Fact p.Prime] [Fact (Irreducible f)] (hmonic : f.Monic) (hdeg : f.natDegree = w) :
    Nat.card (ZMod p) = p ^ 1 ∧ Nat.card (AdjoinRoot f) = p ^ w :=
  sorry

/-- Remark 19.5.3 (2): the standard representations "allow for the implementation of arithmetic
operations in `F` that take time `O(len(q)^2)` on a RAM". For a standard-representation cost carrier
`C` over `F` — with cardinality `q = p ^ w`, the chapter's `len` (`Nat.size`) and its implementation
of arithmetic operations in `F` — the arithmetic running time is big-`O` of `n ↦ n^2`, the source's
`O(len(q)^2)`. -/
theorem remark_19_5_3_arithmetic_bigO
    (C : StandardFiniteFieldRepresentationCosts p w F) :
    C.arithTime =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  sorry

end Ch19

/-
Canonical vocabulary behind Remark 19.5.3: the two standard-representation owners and their
field/cardinality facts (clause 1), and the chapter's asymptotic and integer-`len` vocabulary
(clause 2).
-/
#check @ZMod
#check @ZMod.instField
#check @AdjoinRoot
#check @AdjoinRoot.instField
#check @finrank_quotient_span_eq_natDegree
#check @Asymptotics.IsBigO
#check @Nat.size
#check Ch19.StandardFiniteFieldRepresentationCosts

end


@[expose] public section
namespace ANTLocal.Ch19.StandardArithmetic

open Polynomial

inductive Operation where
  | add | subtract | multiply | inverse | equal

def Operation.tag : Operation → ℤ
  | .add => 0
  | .subtract => 1
  | .multiply => 2
  | .inverse => 3
  | .equal => 4

/-- Equality returns the standard field values 0 or 1. Inversion is used only
on a nonzero element. -/
noncomputable def result {K : Type*} [Field K] (op : Operation) (a b : K) : Option K := by
  classical
  exact match op with
  | .add => some (a + b)
  | .subtract => some (a - b)
  | .multiply => some (a * b)
  | .inverse => if a = 0 then none else some a⁻¹
  | .equal => some (if a = b then 1 else 0)

def primeEncode {p : ℕ} (a : ZMod p) : List ℤ := [(a.val : ℤ)]

noncomputable def quotientEncode {p : ℕ} {f : (ZMod p)[X]} (hf : f.Monic)
    (a : AdjoinRoot f) : List ℤ :=
  List.ofFn (fun i : Fin f.natDegree ↦
    ((AdjoinRoot.modByMonicHom hf a).coeff i.val).val)

noncomputable def quotientHeader {p : ℕ} (f : (ZMod p)[X]) : List ℤ :=
  (p : ℤ) :: (f.natDegree : ℤ) ::
    List.ofFn (fun i : Fin (f.natDegree + 1) ↦ ((f.coeff i.val).val : ℤ))

/-- The standard representations support arithmetic with a fixed finite integer
program for each representation. Its actual runtime on serialized binary
inputs is bounded by C times the squared bit length of the field cardinality. -/
theorem actual_quadratic_field_arithmetic :
    ∃ primeCode quotientCode : IntRAM.Program, ∃ C d : ℕ, 0 < C ∧
      (∀ (p : ℕ) [Fact p.Prime] (op : Operation) (a b value : ZMod p),
        result op a b = some value →
        IntRAM.ComputesWithin primeCode
          ([op.tag, (p : ℤ)] ++ primeEncode a ++ primeEncode b) (primeEncode value)
          ((C : ℝ) * (p.size : ℝ) ^ 2) C d) ∧
      ∀ (p w : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) [Fact (Irreducible f)]
        (hf : f.Monic), 1 < w → f.natDegree = w →
        ∀ (op : Operation) (a b value : AdjoinRoot f), result op a b = some value →
          IntRAM.ComputesWithin quotientCode
            ((op.tag :: quotientHeader f) ++ quotientEncode hf a ++ quotientEncode hf b)
            (quotientEncode hf value)
            ((C : ℝ) * ((p ^ w).size : ℝ) ^ 2) C d := sorry

/-- Draw the w coefficients independently and uniformly from the prime field,
then interpret the coefficient vector as its actual quotient class. -/
noncomputable def sampleQuotient {p w : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : PMF (AdjoinRoot f) :=
  (PMF.uniformOfFintype (Fin w → ZMod p)).map fun a ↦
    AdjoinRoot.mk f (∑ i : Fin w, monomial i.val (a i))

theorem sampleQuotient_uniform {p w : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    [Fact (Irreducible f)] [Fintype (AdjoinRoot f)]
    (hf : f.Monic) (hdegree : f.natDegree = w) :
    sampleQuotient (w := w) f = PMF.uniformOfFintype (AdjoinRoot f) := sorry

end ANTLocal.Ch19.StandardArithmetic
end
