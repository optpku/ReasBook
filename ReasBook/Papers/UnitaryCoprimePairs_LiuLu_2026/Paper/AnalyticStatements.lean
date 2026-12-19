/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.Variance
import Mathlib.Tactic.NormNum

/-! Analytic statements attached to the parsed JSON items. Every unproved claim
is a `Prop` definition, never an assumed theorem. Where a long source passage
has further intermediate algebra, the review records partial coverage. -/
namespace Paper

noncomputable def semiVarianceMain (l m : ℕ) : ℝ :=
  6 * (m.choose 3 : ℝ) * (a1Semi l + 2*a2Semi l + a3Semi l - 4*cSemi l^2) +
  2 * (m.choose 2 : ℝ) * (cSemi l - 2*cSemi l^2 + a4Semi l)

noncomputable def unitaryVarianceMain (l m : ℕ) : ℝ :=
  24 * (m.choose 3 : ℝ) * (aUnitary l - cUnitary l^2) +
  4 * (m.choose 2 : ℝ) * (cUnitary l - cUnitary l^2)

/-- Proposition 3.1: expectation, variance and the following positivity remark. -/
def entry18 : Prop := ∀ l : ℕ, 0 < l →
  AsymptoticTwo l 2 (expectation .semi l)
    (fun m _ => 2 * (m.choose 2 : ℝ) * cSemi l) ∧
  AsymptoticTwo l 3 (variance .semi l) (fun m _ => semiVarianceMain l m) ∧
  cSemi l^2 < a2Semi l ∧ a2Semi l < a1Semi l ∧ a1Semi l < a3Semi l ∧
  0 < a1Semi l + 2*a2Semi l + a3Semi l - 4*cSemi l^2 ∧
  cSemi l^2 < cSemi l ∧ cSemi l^2 < a4Semi l ∧
  0 < cSemi l - 2*cSemi l^2 + a4Semi l

/-- Lemma 3.2. -/
def entry19 : Prop := ∀ l : ℕ, 0 < l →
  AsymptoticOne l (pairProbability .semi l) (cSemi l)

noncomputable def reversedPairProbability (l n : ℕ) : ℝ :=
  (∑ a : Fin n, ∑ b : Fin n,
    if pairGCD .semi (b.val+1) (a.val+1) = l then (1:ℝ) else 0) / (n:ℝ)^2

/-- The exchangeability claim in Remark 2.2.3. The historical prose is not a theorem. -/
def entry20 : Prop := (∀ l n, 0 < l → 2 ≤ n → l ≤ n → pairProbability .semi l n = reversedPairProbability l n) ∧
  ∀ l : ℕ, 0 < l → AsymptoticOne l (reversedPairProbability l) (cSemi l)

def coprimeRange (l n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n/l)).filter (fun d => Nat.Coprime d l)

noncomputable def doublePartial (l n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ d₁ ∈ coprimeRange l n, ∑ d₂ ∈ coprimeRange l n, f d₁ d₂

noncomputable def kernel1 (d₁ d₂ : ℕ) : ℝ :=
  muStar d₁ * muStar d₂ * phi d₁ * phi d₂ /
    ((d₁:ℝ)^2*(d₂:ℝ)^2*(Nat.lcm d₁ d₂:ℝ))
noncomputable def kernel2 (d₁ d₂ : ℕ) : ℝ :=
  muStar d₁ * muStar d₂ / ((d₁:ℝ)*d₂*(Nat.lcm d₁ d₂:ℝ)) *
    factorA d₁ * factorB d₁ d₂
noncomputable def kernel3 (d₁ d₂ : ℕ) : ℝ :=
  muStar d₁ * muStar d₂ / ((d₁:ℝ)*d₂*(Nat.lcm d₁ d₂:ℝ)) * factorC d₁ d₂
noncomputable def kernel4 (d₁ d₂ : ℕ) : ℝ :=
  muStar d₁ * muStar d₂ / (Nat.lcm d₁ d₂:ℝ)^2 * factorB d₂ d₁ * factorB d₁ d₂

/-- The final truncated double-series formula of case (i).
The longer exact change-of-variables/Mobius expansions are separately pending. -/
def entry25Asymptotic : Prop := ∀ l : ℕ, 0 < l → AsymptoticOne l
  (fun n => overlapProbability .semi .sameFirst l n -
    phi l^2/(l:ℝ)^5 * doublePartial l n kernel1) 0

/-- Case (ii), both the truncated double series and its Euler-product evaluation. -/
def entry26Asymptotic : Prop := ∀ l : ℕ, 0 < l →
  AsymptoticOne l (fun n => overlapProbability .semi .chain l n -
    phi l^2/(l:ℝ)^5 * doublePartial l n kernel2) 0 ∧
  AsymptoticOne l (overlapProbability .semi .chain l) (a2Semi l)

noncomputable def forwardChainProbability (l n : ℕ) : ℝ :=
  (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
    if pairGCD .semi (a.val+1) (b.val+1) = l ∧
      pairGCD .semi (b.val+1) (c.val+1) = l then (1:ℝ) else 0) / (n:ℝ)^3

noncomputable def scaledChainProbability (l n : ℕ) : ℝ :=
  (∑ a ∈ Finset.Icc 1 (n/l), ∑ b ∈ Finset.Icc 1 (n/l), ∑ c ∈ Finset.Icc 1 (n/l),
    if Nat.Coprime a l ∧ Nat.Coprime b l ∧
      pairGCD .semi a b = 1 ∧ pairGCD .semi c a = 1 then (1:ℝ) else 0) / (n:ℝ)^3

/-- Case (iii), including the scaled finite sum displayed in the source. -/
def entry27 : Prop := ∀ l n : ℕ, 0 < l → 2 ≤ n → l ≤ n →
  forwardChainProbability l n = scaledChainProbability l n ∧
  forwardChainProbability l n = overlapProbability .semi .chain l n

/-- Case (iv), the truncated double series and its Euler-product evaluation. -/
def entry28Asymptotic : Prop := ∀ l : ℕ, 0 < l →
  AsymptoticOne l (fun n => overlapProbability .semi .sameLast l n -
    phi l/(l:ℝ)^4 * doublePartial l n kernel3) 0 ∧
  AsymptoticOne l (overlapProbability .semi .sameLast l) (a3Semi l)

/-- Equation (3.10). -/
def entry29 : Prop := ∀ l : ℕ, 0 < l →
  (∀ m n : ℕ, 2 ≤ m → 2 ≤ n → l ≤ n →
    orientedOverlapSum .semi l m n false false = orientedOverlapSum .semi l m n true true) ∧
  AsymptoticTwo l 3 (fun m n => orientedOverlapSum .semi l m n false false)
    (fun m _ => 2*(m.choose 3:ℝ)*(a1Semi l+a2Semi l+a3Semi l) + (m.choose 2:ℝ)*cSemi l)

/-- The single-endpoint contribution to the middle orientation. -/
def entry30 : Prop := ∀ l : ℕ, 0 < l →
  AsymptoticOne l (overlapProbability .semi .chain l) (a2Semi l) ∧
  AsymptoticTwo l 3 (fun m n => orientedSingleOverlapSum .semi l m n false true)
    (fun m _ => (m.choose 3:ℝ)*(a1Semi l+4*a2Semi l+a3Semi l))

noncomputable def muDivisorSemi (a b : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 (min a b),
    if d ∣ a ∧ Nat.IsUnitaryDivisor b d then muStar d else 0

noncomputable def reversedMobiusProbability (l n : ℕ) : ℝ :=
  (∑ a ∈ coprimeRange l n, ∑ b ∈ coprimeRange l n,
    muDivisorSemi a b * muDivisorSemi b a) / (n:ℝ)^2

/-- The reverse-pair finite Mobius expansion of Remark 2.2.14. -/
def entry31 : Prop := ∀ l n : ℕ, 0 < l → 2 ≤ n → l ≤ n →
  overlapProbability .semi .reverse l n = reversedMobiusProbability l n

noncomputable def reverseErrorMajorant (n : ℕ) : ℝ :=
  (1/(n:ℝ)) * ∑ d₁ ∈ Finset.Icc 1 n, ∑ d₂ ∈ Finset.Icc 1 n,
    (tau d₁+tau d₂)/(Nat.lcm d₁ d₂:ℝ)

/-- The truncated reverse-pair expansion and the final error estimate.
The middle gcd regrouping inequalities remain a proof task. -/
def entry32 : Prop := ∀ l : ℕ, 0 < l →
  AsymptoticOne l (fun n => overlapProbability .semi .reverse l n -
    phi l^2/(l:ℝ)^4 * doublePartial l n kernel4) 0 ∧
  AsymptoticOne l reverseErrorMajorant 0

noncomputable def lcmTail (l n : ℕ) : ℝ :=
  ∑' d₁ : ℕ, ∑' d₂ : ℕ,
    if 0 < d₁ ∧ n/l < d₂ then 1/(Nat.lcm d₁ d₂:ℝ)^2 else 0

/-- Tail estimate, reverse-pair asymptotic and equation (3.11). -/
def entry33 : Prop := ∀ l : ℕ, 0 < l →
  AsymptoticOne l (lcmTail l) 0 ∧
  AsymptoticOne l (overlapProbability .semi .reverse l) (a4Semi l) ∧
  AsymptoticTwo l 3 (fun m n => orientedOverlapSum .semi l m n false true)
    (fun m _ => (m.choose 3:ℝ)*(a1Semi l+4*a2Semi l+a3Semi l) + (m.choose 2:ℝ)*a4Semi l)

/-- The unsimplified final variance formula in the source. -/
def entry34 : Prop := ∀ l : ℕ, 0 < l →
  AsymptoticTwo l 3 (variance .semi l) (fun m _ =>
    2*(m.choose 3:ℝ)*(3*a1Semi l+6*a2Semi l+3*a3Semi l) +
    2*(m.choose 2:ℝ)*(cSemi l+a4Semi l) -
    4*(6*(m.choose 3:ℝ)+(m.choose 2:ℝ))*cSemi l^2)

/-- Proposition 5.1. -/
def entry39 : Prop := ∀ l : ℕ, 0 < l →
  AsymptoticTwo l 2 (expectation .unitary l)
    (fun m _ => 2*(m.choose 2:ℝ)*cUnitary l) ∧
  AsymptoticTwo l 3 (variance .unitary l) (fun m _ => unitaryVarianceMain l m)

noncomputable def unitaryLocalC (p : ℝ) : ℝ := 1-1/(p*(p+1))+1/(p^2*(p+1))
noncomputable def unitaryLocalA (p : ℝ) : ℝ :=
  1-2/(p*(p+1))+2/(p^2*(p+1))+(p-1)^2/(p^3*(p^2+p+1))

/-- The leading-coefficient positivity assertion; the paper's displayed local
factor identity is preserved separately below, because it requires checking. -/
def entry40 : Prop := ∀ l : ℕ, 0 < l →
  cUnitary l^2 < aUnitary l ∧ 0 < aUnitary l - cUnitary l^2

def entry40LocalIdentity : Prop := ∀ p : ℕ, p.Prime → 3 ≤ p →
  let q : ℝ := p
  unitaryLocalA q - unitaryLocalC q^2 =
    (q-1)^2/(q^3*(q^2+q+1)) - (q-1+1/q)/(q^3*(q+1)^2)

noncomputable def upperUnitaryProbability (l n : ℕ) : ℝ :=
  (2/(n:ℝ)^2) * ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc a n,
    if pairGCD .unitary a b = l then (1:ℝ) else 0

/-- Literal source formula; the diagonal contribution is counted twice on the
right, so this is not exported as a theorem. -/
def entry41 : Prop := ∀ l n : ℕ, 0 < l → 2 ≤ n → l ≤ n →
  pairProbability .unitary l n = upperUnitaryProbability l n

noncomputable def gcdTail (l n : ℕ) : ℝ :=
  ∑' d₁ : ℕ, ∑' d₂ : ℕ,
    if 0 < d₁ ∧ n/l < d₂ then (Nat.gcd d₁ d₂:ℝ)/((d₁:ℝ)^2*(d₂:ℝ)^2) else 0

/-- Equation (3.9) and the resulting Euler product from the appended JSON item. -/
def entry42Asymptotic : Prop := ∀ l : ℕ, 0 < l →
  AsymptoticOne l (gcdTail l) 0 ∧
  AsymptoticOne l (overlapProbability .semi .sameFirst l) (a1Semi l)

end Paper

namespace Paper

/-- A kernel-checked rational counterexample to the displayed local-factor
identity, not a refutation of its intended positivity conclusion. -/
theorem entry40LocalIdentity_false : ¬ entry40LocalIdentity := by
  intro h
  have h3 := h 3 (by decide) (by decide)
  norm_num [unitaryLocalA, unitaryLocalC] at h3

end Paper

namespace Paper

/-- The off-diagonal plus diagonal issue can already be seen at n=2,l=1. -/
theorem pairProbability_unitary_one_two : pairProbability .unitary 1 2 = 3/4 := by
  norm_num [pairProbability, Fin.sum_univ_two, pairGCD]

/-- The source's doubled upper-triangle count includes (1,1) twice. -/
theorem upperUnitaryProbability_one_two : upperUnitaryProbability 1 2 = 1 := by
  norm_num [upperUnitaryProbability, pairGCD, Finset.sum_Icc_succ_top, Finset.filter_singleton]

theorem entry41_false : ¬ entry41 := by
  intro h
  have h2 := h 1 2 (by norm_num) (by norm_num) (by norm_num)
  rw [pairProbability_unitary_one_two, upperUnitaryProbability_one_two] at h2
  norm_num at h2

end Paper

namespace Paper

/-- Exchangeability of two independent identically uniform coordinates. -/
theorem reversedPairProbability_eq (l n : ℕ) :
    reversedPairProbability l n = pairProbability .semi l n := by
  unfold reversedPairProbability pairProbability
  congr 1
  exact Finset.sum_comm

noncomputable def harmonicSum (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 n, 1/(d:ℝ)

noncomputable def powerTail (θ x : ℝ) : ℝ :=
  ∑' d : ℕ, if x < (d:ℝ) then (d:ℝ)^(-θ) else 0

/-- The two preliminary estimates used before the displayed (3.9). -/
def entry42PreliminaryEstimates : Prop :=
  (∃ K > (0:ℝ), ∀ n : ℕ, 2 ≤ n → harmonicSum n ≤ K * Real.log n) ∧
  (∀ ε : ℝ, 0 < ε → ∃ K > (0:ℝ), ∀ x : ℝ, 1 < x →
    Real.log x ≤ K * x^ε) ∧
  (∀ θ : ℝ, 1 < θ → ∃ K > (0:ℝ), ∀ x : ℝ, 1 < x →
    |powerTail θ x| ≤ K*x^(1-θ))

noncomputable def gcdTailUpper (l n : ℕ) : ℝ :=
  (∑' d₂ : ℕ, if n/l < d₂ then
    (1/(d₂:ℝ)^2) * harmonicSum d₂ else 0) +
  (∑' d₂ : ℕ, if n/l < d₂ then
    (1/(d₂:ℝ)) * ∑' d₁ : ℕ, if d₂ < d₁ then 1/(d₁:ℝ)^2 else 0 else 0)

/-- The first comparison in (3.9), kept distinct from its final asymptotic. -/
def entry42TailComparison : Prop := ∃ K > (0:ℝ), ∀ l n : ℕ,
  0 < l → 2 ≤ n → l ≤ n → gcdTail l n ≤ K * gcdTailUpper l n

/-- The Euler-product equality associated to the first overlap kernel. -/
def entry42EulerProduct : Prop := ∀ l : ℕ, 0 < l →
  Summable (fun d : ℕ × ℕ =>
    if 0 < d.1 ∧ 0 < d.2 ∧ Nat.Coprime d.1 l ∧ Nat.Coprime d.2 l
      then kernel1 d.1 d.2 else 0) ∧
  phi l^2/(l:ℝ)^5 * (∑' d : ℕ × ℕ,
    if 0 < d.1 ∧ 0 < d.2 ∧ Nat.Coprime d.1 l ∧ Nat.Coprime d.2 l
      then kernel1 d.1 d.2 else 0) = a1Semi l

end Paper

namespace Paper

noncomputable def scaledMobiusFirst (l n : ℕ) : ℝ :=
  (∑ a ∈ Finset.Icc 1 (n/l), ∑ b ∈ coprimeRange l n, ∑ c ∈ coprimeRange l n,
    muDivisorSemi a b * muDivisorSemi a c) / (n:ℝ)^3

noncomputable def scaledMobiusChain (l n : ℕ) : ℝ :=
  (∑ a ∈ coprimeRange l n, ∑ b ∈ coprimeRange l n, ∑ c ∈ Finset.Icc 1 (n/l),
    muDivisorSemi a b * muDivisorSemi c a) / (n:ℝ)^3

noncomputable def scaledMobiusLast (l n : ℕ) : ℝ :=
  (∑ a ∈ Finset.Icc 1 (n/l), ∑ b ∈ coprimeRange l n, ∑ c ∈ Finset.Icc 1 (n/l),
    muDivisorSemi a b * muDivisorSemi c b) / (n:ℝ)^3

/-- The source's innermost multiple count is represented by exact integer
floor division here, before replacing it by its main term plus O(1). -/
noncomputable def factoredMobiusFirst (l n : ℕ) : ℝ :=
  doublePartial l n (fun d₁ d₂ => muStar d₁ * muStar d₂ *
    countA ((n:ℝ)/l) d₁ l * countA ((n:ℝ)/l) d₂ l *
    (n/(l*Nat.lcm d₁ d₂) : ℕ)) / (n:ℝ)^3

noncomputable def factoredMobiusChain (l n : ℕ) : ℝ :=
  doublePartial l n (fun d₁ d₂ => muStar d₁ * muStar d₂ *
    countB ((n:ℝ)/l) d₁ d₂ l * countA ((n:ℝ)/l) d₁ l *
    (n/(l*d₂) : ℕ)) / (n:ℝ)^3

noncomputable def factoredMobiusLast (l n : ℕ) : ℝ :=
  doublePartial l n (fun d₁ d₂ => muStar d₁ * muStar d₂ *
    countC ((n:ℝ)/l) d₁ d₂ l * (n/(l*d₁) : ℕ) * (n/(l*d₂) : ℕ)) / (n:ℝ)^3

/-- The exact finite count rearrangements preceding the asymptotic in case(i). -/
def entry25FiniteExpansions : Prop := ∀ l n : ℕ, 0 < l → 2 ≤ n → l ≤ n →
  overlapProbability .semi .sameFirst l n = scaledMobiusFirst l n ∧
  scaledMobiusFirst l n = factoredMobiusFirst l n

/-- The exact finite count rearrangements preceding the asymptotic in case(ii). -/
def entry26FiniteExpansions : Prop := ∀ l n : ℕ, 0 < l → 2 ≤ n → l ≤ n →
  overlapProbability .semi .chain l n = scaledMobiusChain l n ∧
  scaledMobiusChain l n = factoredMobiusChain l n

/-- The exact finite count rearrangement preceding the asymptotic in case(iv). -/
def entry28FiniteExpansions : Prop := ∀ l n : ℕ, 0 < l → 2 ≤ n → l ≤ n →
  overlapProbability .semi .sameLast l n = scaledMobiusLast l n ∧
  scaledMobiusLast l n = factoredMobiusLast l n

end Paper

namespace Paper

/-- Complete current interface: exact finite rearrangements and the retained
asymptotic endpoint. The error-estimate proof is still pending. -/
def entry25 : Prop := entry25FiniteExpansions ∧ entry25Asymptotic
def entry26 : Prop := entry26FiniteExpansions ∧ entry26Asymptotic
def entry28 : Prop := entry28FiniteExpansions ∧ entry28Asymptotic

/-- Preliminary estimates, tail comparison, Euler-product identity and endpoint. -/
def entry42 : Prop := entry42PreliminaryEstimates ∧ entry42TailComparison ∧
  entry42EulerProduct ∧ entry42Asymptotic

end Paper
