/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.Model
import UnitaryCoprimePairs_LiuLu_2026.Paper.ArithmeticAsymptotics

/-! Finite overlap sums used by the source proof. The pending equality claims
are propositions, not axioms. `false` preserves orientation, `true` reverses it. -/
namespace Paper

def increasingPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p => p.1 < p.2)

def distinctPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2)

def endpointOverlap {m : ℕ} (p q : Fin m × Fin m) : Prop :=
  p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2

instance {m : ℕ} (p q : Fin m × Fin m) : Decidable (endpointOverlap p q) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

def sharedSize {m : ℕ} (p q : Fin m × Fin m) : ℕ :=
  ({p.1,p.2} ∩ {q.1,q.2} : Finset (Fin m)).card

def orient {m : ℕ} (rev : Bool) (p : Fin m × Fin m) : Fin m × Fin m :=
  if rev then (p.2,p.1) else p

noncomputable def pairMean (kind : PairKind) (l m n : ℕ) (p : Fin m × Fin m) : ℝ :=
  average (fun x : Sample m n => indicator kind l x p.1 p.2)

noncomputable def pairMoment (kind : PairKind) (l m n : ℕ)
    (p q : Fin m × Fin m) : ℝ :=
  average (fun x : Sample m n => indicator kind l x p.1 p.2 * indicator kind l x q.1 q.2)

noncomputable def pairCovariance (kind : PairKind) (l m n : ℕ)
    (p q : Fin m × Fin m) : ℝ :=
  pairMoment kind l m n p q - pairMean kind l m n p * pairMean kind l m n q

noncomputable def allCovariance (kind : PairKind) (l m n : ℕ) : ℝ :=
  ∑ p ∈ distinctPairs m, ∑ q ∈ distinctPairs m, pairCovariance kind l m n p q

noncomputable def overlappingCovariance (kind : PairKind) (l m n : ℕ) : ℝ :=
  ∑ p ∈ distinctPairs m, ∑ q ∈ distinctPairs m,
    if endpointOverlap p q then pairCovariance kind l m n p q else 0

noncomputable def overlappingMoment (kind : PairKind) (l m n : ℕ) : ℝ :=
  ∑ p ∈ distinctPairs m, ∑ q ∈ distinctPairs m,
    if endpointOverlap p q then pairMoment kind l m n p q else 0

noncomputable def overlappingMeanProduct (kind : PairKind) (l m n : ℕ) : ℝ :=
  ∑ p ∈ distinctPairs m, ∑ q ∈ distinctPairs m,
    if endpointOverlap p q then pairMean kind l m n p * pairMean kind l m n q else 0

noncomputable def orientedOverlapSum (kind : PairKind) (l m n : ℕ)
    (r₁ r₂ : Bool) : ℝ :=
  ∑ p ∈ increasingPairs m, ∑ q ∈ increasingPairs m,
    if endpointOverlap p q then
      pairMoment kind l m n (orient r₁ p) (orient r₂ q) else 0

noncomputable def orientedSingleOverlapSum (kind : PairKind) (l m n : ℕ)
    (r₁ r₂ : Bool) : ℝ :=
  ∑ p ∈ increasingPairs m, ∑ q ∈ increasingPairs m,
    if sharedSize p q = 1 then
      pairMoment kind l m n (orient r₁ p) (orient r₂ q) else 0

def overlapCasePredicate {m : ℕ} (o : OverlapKind)
    (pq : (Fin m × Fin m) × (Fin m × Fin m)) : Prop :=
  sharedSize pq.1 pq.2 = 1 ∧ match o with
    | .sameFirst => pq.1.1 = pq.2.1
    | .chain => pq.1.1 = pq.2.2
    | .sameLast => pq.1.2 = pq.2.2
    | .reverse => pq.1.2 = pq.2.1

instance {m : ℕ} (o : OverlapKind)
    (pq : (Fin m × Fin m) × (Fin m × Fin m)) : Decidable (overlapCasePredicate o pq) := by
  cases o <;> unfold overlapCasePredicate <;> infer_instance

/-- The number of ordered increasing edge pairs in an overlap case. -/
def overlapCaseCount (m : ℕ) (o : OverlapKind) : ℕ :=
  (((increasingPairs m).product (increasingPairs m)).filter (overlapCasePredicate o)).card

/-- The source's two-overlap count; source index ordering forces equal edges. -/
def doubleOverlapCount (m : ℕ) : ℕ :=
  ((increasingPairs m).product (increasingPairs m) |>.filter (fun pq =>
    sharedSize pq.1 pq.2 = 2)).card

/-- Exact finite expectation decomposition and its asymptotic conclusion. -/
def entry21 : Prop := ∀ l : ℕ, 0 < l →
  (∀ m n : ℕ, 2 ≤ m → 2 ≤ n → l ≤ n →
    expectation .semi l m n =
      (∑ p ∈ increasingPairs m, pairMean .semi l m n p) +
      ∑ p ∈ increasingPairs m, pairMean .semi l m n (p.2,p.1)) ∧
  AsymptoticTwo l 2 (expectation .semi l)
    (fun m _ => 2 * (m.choose 2 : ℝ) * cSemi l)

/-- Equation (3.7), with the independence cancellation as an explicit clause. -/
def entry22 : Prop := ∀ l m n : ℕ, 0 < l → 2 ≤ m → 2 ≤ n → l ≤ n →
  variance .semi l m n =
    average (fun x => count .semi l m n x ^ 2) - expectation .semi l m n ^ 2 ∧
  variance .semi l m n = allCovariance .semi l m n ∧
  (∀ p ∈ distinctPairs m, ∀ q ∈ distinctPairs m, ¬ endpointOverlap p q →
    pairMoment .semi l m n p q = pairMean .semi l m n p * pairMean .semi l m n q) ∧
  variance .semi l m n = overlappingCovariance .semi l m n ∧
  variance .semi l m n = overlappingMoment .semi l m n - overlappingMeanProduct .semi l m n

/-- Equation (3.8): four orientations, followed by the equal middle sums. -/
def entry23 : Prop := ∀ l m n : ℕ, 0 < l → 2 ≤ m → 2 ≤ n → l ≤ n →
  overlappingMoment .semi l m n =
    orientedOverlapSum .semi l m n false false +
    orientedOverlapSum .semi l m n false true +
    orientedOverlapSum .semi l m n true false +
    orientedOverlapSum .semi l m n true true ∧
  overlappingMoment .semi l m n =
    orientedOverlapSum .semi l m n false false +
    2 * orientedOverlapSum .semi l m n false true +
    orientedOverlapSum .semi l m n true true

/-- Both combinatorial counts and the repeated-variable moment reduction. -/
def entry24 : Prop :=
  (∀ m : ℕ, 2 ≤ m → doubleOverlapCount m = m.choose 2 ∧
    overlapCaseCount m .sameFirst = 2 * m.choose 3 ∧
    overlapCaseCount m .chain = m.choose 3 ∧
    overlapCaseCount m .reverse = m.choose 3 ∧
    overlapCaseCount m .sameLast = 2 * m.choose 3) ∧
  (∀ l m n : ℕ, 0 < l → 2 ≤ m → 2 ≤ n → l ≤ n →
    ∀ p ∈ increasingPairs m, pairMoment .semi l m n p p = pairMean .semi l m n p) ∧
  (∀ l : ℕ, 0 < l → AsymptoticOne l (pairProbability .semi l) (cSemi l))

end Paper
