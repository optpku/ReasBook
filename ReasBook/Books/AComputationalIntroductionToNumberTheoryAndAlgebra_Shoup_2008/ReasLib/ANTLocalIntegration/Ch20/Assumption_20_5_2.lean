/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_11
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_5_3
@[expose] public section
open scoped Classical
open Polynomial
namespace ANTLocal.Ch20
noncomputable def oddNoSplitProbability {E : Type*} [Field E] [Fintype E] (r : ℕ) : ℚ := by
  classical
  let zero (a : E) := a^((Fintype.card E-1)/2)-1=0
  exact ((Finset.univ.filter (fun a : Fin r → E ↦
    (∀ i, zero (a i)) ∨ (∀ i, ¬ zero (a i)))).card:ℚ)/(Fintype.card E)^r
theorem odd_failure_bound {E : Type*} [Field E] [Fintype E]
    (h2 : (2:E) ≠ 0) (r : ℕ) (hr : 2 ≤ r) :
    oddNoSplitProbability (E := E) r=
      (((Fintype.card E:ℚ)-1)/(2*Fintype.card E))^r+
        (((Fintype.card E:ℚ)+1)/(2*Fintype.card E))^r ∧
    oddNoSplitProbability (E := E) r ≤
      (1/2:ℚ)*(1+1/(Fintype.card E:ℚ)^2) ∧
    oddNoSplitProbability (E := E) 2=
      (1/2:ℚ)*(1+1/(Fintype.card E:ℚ)^2) ∧
    oddNoSplitProbability (E := E) r ≤ (5/9:ℚ) := by sorry
theorem odd_gcd_split {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}
    (k : ℕ) (f : Fin r → F[X]) (a : F[X])
    (hf : ∀ i, (f i).Monic ∧ Irreducible (f i)) (hd : Function.Injective f) :
    monicGCD ((oddSplitter (F := F) k).comp a) (∏ i, f i)=
      ∏ i, if f i ∣ (oddSplitter (F := F) k).comp a then f i else 1 := by sorry
/-- The failure law comes from the actual CRT residues of a uniform
degree-bounded polynomial, rather than an arbitrary family of masks. -/
theorem odd_source_mask_and_failure {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hodd : ringChar F ≠ 2) (k r : ℕ) (hk : 0 < k) (hr : 2 ≤ r)
    (g : Fin r → F[X]) (hg : ∀ i, (g i).Monic ∧ Irreducible (g i) ∧ (g i).natDegree = k)
    (hd : Function.Injective g) :
    let f := ∏ i, g i
    let qk := (Fintype.card F:ℚ)^k
    let p := (qk-1)/(2*qk)
    (∀ mask : Fin r → Bool,
      polynomialProbability F f.natDegree (fun a ↦
        ∀ i, g i ∣ (oddSplitter (F := F) k).comp a ↔ mask i = true) =
          ∏ i, if mask i then p else 1-p) ∧
    polynomialProbability F f.natDegree (fun a ↦
      let d := monicGCD ((oddSplitter (F := F) k).comp a) f
      d=1 ∨ d=f) = p^r+(1-p)^r ∧
    p^r+(1-p)^r ≤ (5/9:ℚ) := by sorry
end ANTLocal.Ch20
