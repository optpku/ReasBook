/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldOperationStatements
/-! Tight B2 family and the source's LOCAL M1-cost assumption. Operation
counts below are from actual executions of an M1 evaluator, not free cost
fields attached to factors. One mandatory large-factor call in each active
round already supplies the lower bound; other B2 work is nonnegative. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch20.BerlekampLower
open Polynomial ANTLocal.Computation ANTLocal.Ch20.Berlekamp
def familyPolynomial {F : Type*} [Field F] [Fintype F] (g : F[X]) : F[X] :=
  (X^(Fintype.card F)-X)*g
def width (F : Type*) [Fintype F] : ℕ := Nat.log 2 (Fintype.card F)

/-- A real complete run of the local M1 evaluator. -/
structure M1Run (F : Type*) [Field F] [Fintype F] (code : FieldRAM.Program) where
  h : F[X]
  beta : F[X]
  monic : h.Monic
  positive_degree : 0<h.natDegree
  reduced : beta.degree<h.degree
  output : FieldRAM.Output F
  fuel : ℕ
  ops : ℕ
  space : ℕ
  executes : FieldRAM.Executes code (polynomialInput [Fintype.card F] [h,beta])
    output fuel ops space
  correct : polynomialOutput output (((splitter F).comp beta)%ₘh)

def TotalM1 (F : Type*) [Field F] [Fintype F] (code : FieldRAM.Program) : Prop :=
  ∀ h beta : F[X], h.Monic → 0<h.natDegree → beta.degree<h.degree →
    ∃ R : M1Run F code, R.h=h ∧ R.beta=beta

/-- Exactly the exercise's assumed per-call lower cost, quantified on actual
successful local executions. It is not the desired full-run lower bound. -/
def LocalM1LowerBound (F : Type*) [Field F] [Fintype F]
    (code : FieldRAM.Program) (c : ℝ) : Prop :=
  ∀ R : M1Run F code,
    c*(R.h.natDegree:ℝ)^2*Nat.size (Fintype.card F) ≤ R.ops

theorem family_exists (F : Type*) [Field F] [Fintype F] (hchar : ringChar F=2) :
    ∃ g : F[X], g.Monic ∧ Irreducible g ∧ g.natDegree=Fintype.card F ∧
      (familyPolynomial g).Monic ∧ Squarefree (familyPolynomial g) ∧
      (familyPolynomial g).natDegree=2*Fintype.card F ∧
      Nat.card {h : F[X] // h.Monic ∧ Irreducible h ∧ h∣familyPolynomial g}=
        Fintype.card F+1 := by sorry

theorem active_prefix_pigeonhole (r n : ℕ) (hr : 2^n<r) :
    ANTLocal.Ch20.EDFPartitions.activeProbability r n=1 := by sorry

/-- Every round splits each current block into at most two blocks. For
q+1 factors over F_q, the first log2(q)+1 rounds are therefore mandatory. -/
theorem mandatory_rounds_and_large_block (F : Type*) [Field F] [Fintype F]
    (hchar : ringChar F=2) (g : F[X]) (hg : g.Monic) (hi : Irreducible g)
    (hdeg : g.natDegree=Fintype.card F)
    (b : Fin (Fintype.card F+1) → F[X]) (hb : ValidBasis (familyPolynomial g) b)
    (draws : ℕ → Fin (Fintype.card F+1) → F) :
    ∀ t : ℕ, t≤width F →
      (b2Trace (familyPolynomial g) b draws t).card<Fintype.card F+1 ∧
      ∃ h∈b2Trace (familyPolynomial g) b draws t, g∣h ∧ Fintype.card F≤h.natDegree := by sorry

/-- At least one ACTUAL M1 call on a degree≥q block in every mandatory
round. Their sum is already Ω(ell² len(ell) len(q)), path by path, hence also
in expectation under the algorithm's independent uniform draws. -/
theorem mandatory_actual_calls_lower (F : Type*) [Field F] [Fintype F]
    (hchar : ringChar F=2) (g : F[X]) (hg : g.Monic) (hi : Irreducible g)
    (hdeg : g.natDegree=Fintype.card F)
    (b : Fin (Fintype.card F+1) → F[X]) (hb : ValidBasis (familyPolynomial g) b)
    (draws : ℕ → Fin (Fintype.card F+1) → F)
    (evaluator : FieldRAM.Program) (htotal : TotalM1 F evaluator)
    (c : ℝ) (hc : 0<c) (hlower : LocalM1LowerBound F evaluator c) :
    ∃ calls : Fin (width F+1) → M1Run F evaluator,
      (∀ t, (calls t).h∈b2Trace (familyPolynomial g) b draws t.val ∧
        g∣(calls t).h ∧ (calls t).beta=
          samplePolynomial b (draws t.val)%ₘ(calls t).h) ∧
      (c/8)*( (familyPolynomial g).natDegree:ℝ)^2*
        Nat.size (familyPolynomial g).natDegree*Nat.size (Fintype.card F) ≤
          ∑ t, ((calls t).ops:ℝ) := by sorry

open scoped ENNReal
/-- A finite prefix of independent uniform coefficient vectors. This is the
actual B2 randomness, not independent labels assigned to the factors. -/
abbrev CoefficientPrefix (F : Type*) (r n : ℕ) := Fin n → Fin r → F

def extendPrefix {F : Type*} [Zero F] {r n : ℕ}
    (a : CoefficientPrefix F r n) : ℕ → Fin r → F :=
  fun t ↦ if ht : t<n then a ⟨t,ht⟩ else fun _ ↦ 0

def activeBlocks {F : Type*} [Field F] [Fintype F] {r n : ℕ}
    (f : F[X]) (b : Fin r → F[X]) (a : CoefficientPrefix F r n)
    (t : Fin n) : Finset F[X] :=
  let H := b2Trace f b (extendPrefix a) t.val
  if H.card<r then H else ∅

/-- Receipts for EVERY local evaluator invocation in the first n active B2
rounds. Each receipt contains FieldRAM.Executes, the exact current block,
and the true reduced random linear combination. No cost field is postulated. -/
structure M1PrefixReceipt {F : Type*} [Field F] [Fintype F]
    (evaluator : FieldRAM.Program) {r n : ℕ} (f : F[X])
    (b : Fin r → F[X]) (a : CoefficientPrefix F r n) where
  call : (t : Fin n) → (h : activeBlocks f b a t) → M1Run F evaluator
  block_eq : ∀ t h, (call t h).h=h.val
  beta_eq : ∀ t h,
    (call t h).beta=samplePolynomial b (a t)%ₘh.val

def receiptOps {F : Type*} [Field F] [Fintype F]
    {evaluator : FieldRAM.Program} {r n : ℕ} {f : F[X]}
    {b : Fin r → F[X]} {a : CoefficientPrefix F r n}
    (receipt : M1PrefixReceipt evaluator f b a) : ℕ :=
  ∑ t : Fin n, ∑ h : activeBlocks f b a t, (receipt.call t h).ops

/-- Minimum among genuine complete local-execution receipts. Determinism makes
all successful receipts have the same arithmetic charge. TotalM1 and the B2
invariants ensure this set is nonempty; it is not an unconstrained cost oracle. -/
def prefixM1Ops {F : Type*} [Field F] [Fintype F]
    (evaluator : FieldRAM.Program) {r n : ℕ} (f : F[X])
    (b : Fin r → F[X]) (a : CoefficientPrefix F r n) : ℕ :=
  sInf {k : ℕ | ∃ receipt : M1PrefixReceipt evaluator f b a, receiptOps receipt=k}

def expectedPrefixM1Ops {F : Type*} [Field F] [Fintype F]
    (evaluator : FieldRAM.Program) {r : ℕ} (f : F[X])
    (b : Fin r → F[X]) (n : ℕ) : ℝ≥0∞ :=
  ∑ a : CoefficientPrefix F r n,
    PMF.uniformOfFintype (CoefficientPrefix F r n) a * (prefixM1Ops evaluator f b a : ℝ≥0∞)

def callerInput {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (b : Fin r → F[X]) : FieldRAM.Input F :=
  polynomialInput [Fintype.card F,r] (f::List.ofFn b)

/-- Structural subroutine-accounting coupling. Its first marginal is exactly
independent uniform coefficient vectors; its second marginal is the ACTUAL
finite caller run. In every support pair all local M1 calls have real execution
receipts and their summed charges are a sub-budget of actual state.fieldOps.
No total lower bound, target asymptotic function or free accounting field occurs
in this contract. Fixed fuel is possible because F and each finite prefix are
finite and every local evaluator call terminates. -/
def AccountedPrefix {F : Type*} [Field F] [Fintype F]
    (evaluator : FieldRAM.Program) (caller : RandomFieldRAM.Program)
    {r : ℕ} (f : F[X]) (b : Fin r → F[X]) (n : ℕ) : Prop :=
  ∃ fuel : ℕ, ∃ joint : PMF (CoefficientPrefix F r n × FieldRAM.State F),
    joint.map (fun z ↦ z.1)=PMF.uniformOfFintype (CoefficientPrefix F r n) ∧
    joint.map (fun z ↦ z.2)=RandomFieldRAM.run caller (callerInput f b) fuel ∧
    ∀ z∈joint.support, ∃ receipt : M1PrefixReceipt evaluator f b z.1,
      receiptOps receipt≤z.2.fieldOps

/-- An actual finite B2 implementation using the given evaluator as a local
subroutine. This contract requires true termination/correct factor output and
accounting of every active-block evaluation, for all fields/valid B2 inputs.
It assumes no global lower bound on any caller run. -/
def FaithfulB2Caller (evaluator : FieldRAM.Program) (caller : RandomFieldRAM.Program) : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] (r : ℕ) (f : F[X]) (b : Fin r → F[X]),
    f.Monic → Squarefree f → 0<f.natDegree → ValidBasis f b → TotalM1 F evaluator →
      (⨆ fuel : ℕ, RandomFieldRAM.doneProbability caller (callerInput f b) fuel)=1 ∧
      (∀ fuel state, state∈(RandomFieldRAM.run caller (callerInput f b) fuel).support →
        state.status=.done → CompleteFactorization f (FieldRAM.readOutput state)) ∧
      ∀ n : ℕ, AccountedPrefix evaluator caller f b n

/-- A finite interpreter/inline compilation of the source B2 loop can invoke
any finite total local M1 program with saved caller state and input/output
relocation. Uniform field instructions generate its coefficients; all evaluator
arithmetic charges are retained in the real caller state. This is an existence
of an actual finite program, not an assumption that a hypothetical caller has
the desired asymptotic lower cost. Proof compilation remains sorry, as allowed
for this Statement-only task. -/
theorem compile_actual_b2_caller (evaluator : FieldRAM.Program) :
    ∃ caller : RandomFieldRAM.Program, FaithfulB2Caller evaluator caller := by sorry

theorem prefix_receipt_exists {F : Type*} [Field F] [Fintype F]
    (evaluator : FieldRAM.Program) (ht : TotalM1 F evaluator)
    {r n : ℕ} (f : F[X]) (b : Fin r → F[X]) (a : CoefficientPrefix F r n)
    (hm : f.Monic) (hs : Squarefree f) (hp : 0<f.natDegree) (hb : ValidBasis f b) :
    Nonempty (M1PrefixReceipt evaluator f b a) := by sorry

/-- Formal expectation bridge: coupling domination by actual state charges
implies domination by RandomFieldRAM.expectedFieldOps, defined from run's
finite-prefix PMFs. This is the missing budget-to-expectation implication. -/
theorem actual_expected_cost_dominates_prefix {F : Type*} [Field F] [Fintype F]
    (evaluator : FieldRAM.Program) (caller : RandomFieldRAM.Program)
    {r : ℕ} (f : F[X]) (b : Fin r → F[X]) (n : ℕ)
    (ha : AccountedPrefix evaluator caller f b n) :
    expectedPrefixM1Ops evaluator f b n≤
      RandomFieldRAM.expectedFieldOps caller (callerInput f b) := by sorry

/-- Uniform averaging of the mandatory REAL local-call budget; all receipts,
not only a selected pathwise list, are charged. -/
theorem expected_mandatory_budget_lower (F : Type*) [Field F] [Fintype F]
    (hchar : ringChar F=2) (g : F[X]) (hg : g.Monic) (hi : Irreducible g)
    (hdeg : g.natDegree=Fintype.card F)
    (b : Fin (Fintype.card F+1) → F[X]) (hb : ValidBasis (familyPolynomial g) b)
    (evaluator : FieldRAM.Program) (ht : TotalM1 F evaluator)
    (c : ℝ) (hc : 0<c) (hl : LocalM1LowerBound F evaluator c) :
    ENNReal.ofReal ((c/8)*((familyPolynomial g).natDegree:ℝ)^2*
      Nat.size (familyPolynomial g).natDegree*Nat.size (Fintype.card F))≤
        expectedPrefixM1Ops evaluator (familyPolynomial g) b (width F+1) := by sorry

/-- This is a lower bound on actual COMPLETE B2 execution cost, not merely on
some evaluator calls chosen independently of the caller. -/
theorem actual_complete_expected_lower (F : Type*) [Field F] [Fintype F]
    (hchar : ringChar F=2) (g : F[X]) (hg : g.Monic) (hi : Irreducible g)
    (hdeg : g.natDegree=Fintype.card F)
    (b : Fin (Fintype.card F+1) → F[X]) (hb : ValidBasis (familyPolynomial g) b)
    (evaluator : FieldRAM.Program) (caller : RandomFieldRAM.Program)
    (hcaller : FaithfulB2Caller evaluator caller) (ht : TotalM1 F evaluator)
    (c : ℝ) (hc : 0<c) (hl : LocalM1LowerBound F evaluator c) :
    ENNReal.ofReal ((c/8)*((familyPolynomial g).natDegree:ℝ)^2*
      Nat.size (familyPolynomial g).natDegree*Nat.size (Fintype.card F))≤
        RandomFieldRAM.expectedFieldOps caller (callerInput (familyPolynomial g) b) := by sorry

/-- One positive constant for the entire binary-field input family. Allowing
c to decrease with q would not prove a family Omega bound. -/
def UniformLocalM1Assumption (evaluator : FieldRAM.Program) (c : ℝ) : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F], ringChar F=2 →
    TotalM1 F evaluator ∧ LocalM1LowerBound F evaluator c

theorem family_basis_exists (F : Type*) [Field F] [Fintype F]
    (hchar : ringChar F=2) (g : F[X]) (hg : g.Monic) (hi : Irreducible g)
    (hdeg : g.natDegree=Fintype.card F) :
    ∃ b : Fin (Fintype.card F+1) → F[X], ValidBasis (familyPolynomial g) b := by sorry

/-- Source-faithful uniform tight family: a single ACTUAL finite B2 caller,
correctly using the assumed local evaluator, and the same c/8 for every F_q.
As binary finite-field sizes q=2^w are unbounded, ell=2q is an unbounded family. -/
theorem uniform_actual_expected_tight_family (evaluator : FieldRAM.Program)
    (c : ℝ) (hc : 0<c) (hu : UniformLocalM1Assumption evaluator c) :
    ∃ caller : RandomFieldRAM.Program, FaithfulB2Caller evaluator caller ∧
      ∀ (F : Type*) [Field F] [Fintype F], ringChar F=2 →
        ∃ g : F[X], g.Monic ∧ Irreducible g ∧ g.natDegree=Fintype.card F ∧
          (familyPolynomial g).Monic ∧ Squarefree (familyPolynomial g) ∧
          (familyPolynomial g).natDegree=2*Fintype.card F ∧
          (∃ b : Fin (Fintype.card F+1) → F[X], ValidBasis (familyPolynomial g) b) ∧
          ∀ b : Fin (Fintype.card F+1) → F[X], ValidBasis (familyPolynomial g) b →
            ENNReal.ofReal ((c/8)*((familyPolynomial g).natDegree:ℝ)^2*
              Nat.size (familyPolynomial g).natDegree*Nat.size (Fintype.card F))≤
              RandomFieldRAM.expectedFieldOps caller (callerInput (familyPolynomial g) b) := by sorry
end ANTLocal.Ch20.BerlekampLower
