/-
Authors: Yankun Wang
-/

module
public import Mathlib.Algebra.Polynomial.FieldDivision
@[expose] public section
open Polynomial
namespace ANTLocal.Ch17
def EuclideanTrace {F : Type*} [Field F] (g h : F[X]) (l : ℕ)
    (r q : ℕ → F[X]) : Prop :=
  r 0=g ∧ r 1=h ∧ r l ≠ 0 ∧ r (l+1)=0 ∧
    (h=0 ↔ l=0) ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ l →
      r (i-1)=r i*q i+r (i+1) ∧ (r (i+1)).degree < (r i).degree
theorem euclidean_trace_exists {F : Type*} [Field F] [DecidableEq F]
    (g h : F[X]) (hg : g ≠ 0) (hdeg : h.degree ≤ g.degree) :
    ∃ (l : ℕ) (r q : ℕ → F[X]), EuclideanTrace g h l r q ∧
      r l * C (r l).leadingCoeff⁻¹ = (EuclideanDomain.gcd g h * Polynomial.C (EuclideanDomain.gcd g h).leadingCoeff⁻¹) ∧
      (h ≠ 0 → l ≤ h.natDegree+1) := by
        let μ (f : F[X]) := if f = 0 then 0 else f.natDegree + 1
        have hnormalize (f : F[X]) : normalize f = f * C f.leadingCoeff⁻¹ := by
          by_cases hf : f = 0
          · simp [hf]
          · rw [normalize_apply, Polynomial.coe_normUnit, CommGroupWithZero.coe_normUnit]
            exact leadingCoeff_ne_zero.mpr hf
        have hcomm (a b : F[X]) : normalize (EuclideanDomain.gcd a b) = normalize (EuclideanDomain.gcd b a) := by
          apply normalize_eq_normalize
          · exact EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)
          · exact EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)
        have main (k : ℕ) : ∀ b : F[X], μ b = k → ∀ a : F[X], a ≠ 0 → b.degree ≤ a.degree →
            ∃ (l : ℕ) (r q : ℕ → F[X]), EuclideanTrace a b l r q ∧
              r l * C (r l).leadingCoeff⁻¹ =
                EuclideanDomain.gcd a b * C (EuclideanDomain.gcd a b).leadingCoeff⁻¹ ∧
              (b ≠ 0 → l ≤ b.natDegree + 1) := by
          induction k using Nat.strong_induction_on with
          | h k ih =>
            intro b hμ a ha hab
            by_cases hb : b = 0
            · subst b
              let r (n : ℕ) : F[X] := if n = 0 then a else 0
              refine ⟨0, r, fun _ ↦ 0, ?_, ?_, ?_⟩
              · refine ⟨by simp [r], by simp [r], by simpa [r] using ha, by simp [r], by simp, ?_⟩
                intro i hi hi'
                omega
              · simp [r]
              · simp
            · have hlt := degree_mod_lt a hb
              have hμlt : μ (a % b) < k := by
                rw [← hμ]
                by_cases hm : a % b = 0
                · simp [μ, hm, hb]
                · simp only [μ, if_neg hm, if_neg hb]
                  have hnd := natDegree_lt_natDegree hm hlt
                  omega
              obtain ⟨l, r, q, htrace, hn, hlen⟩ := ih _ hμlt (a % b) rfl b hb hlt.le
              obtain ⟨h0, h1, hl, hl1, hz, hstep⟩ := htrace
              let rnew (n : ℕ) : F[X] := Nat.casesOn n a r
              let qnew (n : ℕ) : F[X] := if n = 1 then a / b else q (n - 1)
              refine ⟨l + 1, rnew, qnew, ?_, ?_, ?_⟩
              · refine ⟨rfl, h0, hl, hl1, ?_, ?_⟩
                · simp [hb]
                · intro i hi hi'
                  cases i with
                  | zero => omega
                  | succ j =>
                    by_cases hj : j = 0
                    · subst j
                      change a = r 0 * (a / b) + r 1 ∧ (r 1).degree < (r 0).degree
                      rw [h0, h1]
                      exact ⟨(EuclideanDomain.div_add_mod a b).symm, hlt⟩
                    · have hp : rnew j = r (j - 1) := by
                        cases j with
                        | zero => contradiction
                        | succ j => simp [rnew]
                      have hq : qnew (j + 1) = q j := by simp [qnew, hj]
                      change rnew j = r j * qnew (j + 1) + r (j + 1) ∧ (r (j + 1)).degree < (r j).degree
                      rw [hp, hq]
                      exact hstep j (by omega) (by omega)
              · change r l * C (r l).leadingCoeff⁻¹ = _
                rw [hn, ← hnormalize (EuclideanDomain.gcd b (a % b)),
                  ← hnormalize (EuclideanDomain.gcd a b), hcomm b (a % b), ← EuclideanDomain.gcd_val b a]
                exact hcomm b a
              · intro _
                by_cases hm : a % b = 0
                · have hl0 := hz.mp hm
                  omega
                · have hnd := natDegree_lt_natDegree hm hlt
                  have hll := hlen hm
                  omega
        exact main _ h rfl g hg hdeg
end ANTLocal.Ch17
