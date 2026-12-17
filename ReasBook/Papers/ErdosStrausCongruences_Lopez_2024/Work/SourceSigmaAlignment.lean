/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.Work.SigmaSource
import ErdosStrausCongruences_Lopez_2024.Work.PrimeSigma

namespace ESExperiment

/-- The a=1 specialization gives an actual Type A equation. -/
theorem sigma_a_one_typeA {n b c d : ℕ}
    (hn : 0 < n) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 4 * b * c * d = 1 + b + n * c) : TypeAWith n d b (c * n) := by
  refine ⟨hd,hb,Nat.mul_pos hc hn,?_⟩
  calc
    4*(d*(b*(c*n))) = n*(4*b*c*d) := by ring
    _ = n*(1+b+n*c) := by rw [he]
    _ = n*(1+b+c*n) := by ring

/-- The b=1 specialization gives an actual Type A equation. -/
theorem sigma_b_one_typeA {n a c d : ℕ}
    (hn : 0 < n) (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (he : 4 * a * c * d = a + 1 + n * c) : TypeAWith n d a (c * n) := by
  refine ⟨hd,ha,Nat.mul_pos hc hn,?_⟩
  calc
    4*(d*(a*(c*n))) = n*(4*a*c*d) := by ring
    _ = n*(a+1+n*c) := by rw [he]
    _ = n*(1+a+c*n) := by ring

theorem sigma_a_one_hasTypeA {n b c d : ℕ}
    (hn : 0 < n) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 4 * b * c * d = 1 + b + n * c) : HasTypeA n :=
  ⟨d,b,c*n,sigma_a_one_typeA hn hb hc hd he⟩

theorem sigma_b_one_hasTypeA {n a c d : ℕ}
    (hn : 0 < n) (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (he : 4 * a * c * d = a + 1 + n * c) : HasTypeA n :=
  ⟨d,a,c*n,sigma_b_one_typeA hn ha hc hd he⟩

/-- The c=1 specialization gives an actual Type B witness. -/
theorem sigma_c_one_typeBAt {n a b d : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (he : 4 * a * b * d = a + b + n) : TypeBAt n d := by
  refine ⟨a,b,ha,hb,?_⟩
  calc
    4*(d*(a*b)) = 4*a*b*d := by ring
    _ = a+b+n := he
    _ = n+a+b := by omega

theorem sigma_c_one_typeB {n a b d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (he : 4 * a * b * d = a + b + n) : TypeB n :=
  ⟨d,hd,sigma_c_one_typeBAt ha hb he⟩

/-- On positive integral source points, coprimality is both necessary and
sufficient for the displayed projection to have Type II. -/
theorem positive_sigma_typeII_iff {n a b c d : ℕ}
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 4 * a * b * c * d = a + b + n * c) :
    TypeII n (a*b*d) (a*c*d*n) (b*c*d*n) ↔ Nat.gcd n (a*b*d) = 1 := by
  constructor
  · intro h
    exact h.2.2.2
  · intro hcop
    exact SigmaSource.positive_integral_typeII hn ha hb hc hd he hcop

namespace SigmaSource

def sixCoordinates : Coordinates := ⟨1,1,1,2,2,7⟩

theorem sixCoordinates_mem : SigmaII (6 : ℂ) sixCoordinates := by
  constructor <;> norm_num [sixCoordinates]

end SigmaSource

/-- All six coordinates of this source-domain example are positive, but the
projected first denominator is not coprime to composite n=6. -/
theorem composite_sigma_example :
    4*(1:ℕ)*1*1*2 = 1+1+6*1 ∧
    Nat.gcd 6 (1*1*2) ≠ 1 ∧ Solution 6 2 12 12 ∧ ¬ TypeII 6 2 12 12 := by
  refine ⟨by decide,by decide,?_,?_⟩
  · norm_num [Solution]
  · intro h
    exact (by decide : Nat.gcd 6 2 ≠ 1) h.2.2.2

end ESExperiment
