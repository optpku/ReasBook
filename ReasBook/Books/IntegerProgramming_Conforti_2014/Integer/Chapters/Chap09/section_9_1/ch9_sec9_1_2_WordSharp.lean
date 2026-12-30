/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordDirection
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPointCost

/-! Check either answer directly against the input ellipsoid. No change
matrices or reduction trace occur in this verification procedure. -/
namespace FlatnessBits.WordSharp
open Columns Polynomial FlatnessGeometry FlatnessSupport
variable {n : ℕ} (C : Shape n) (a : Fin n → ℚ)
abbrev Answer (k : ℕ) := Sum (Fin k → ℤ) (Fin k → ℤ)

def run : Answer n → Option (Bool × ℕ)
  | .inl z => WordMembership.ellipsoid (WordPoint.input z) C a
  | .inr d => WordDirection.fromDisplacement C d

def Valid : Answer n → Prop
  | .inl z => Int.cast ∘ z ∈ E C a
  | .inr d => d ≠ 0 ∧ directional_width (E C a) d ≤ ellipsoid_flatness_bound n

theorem represents (x : Answer n) :
    Valid C a x ↔ ∃ c : FromReduction.Cert (E C a), encodeAnswer x = encodeSharp c := by
  constructor
  · cases x with
    | inl z => exact fun h ↦ ⟨.inl ⟨z,h⟩,rfl⟩
    | inr d =>
      intro h
      obtain ⟨h0,hw⟩ := h
      exact ⟨.inr ⟨⟨d,h0,hw.trans (ellipsoidFlatnessBound_le_flatDirectionBound n)⟩,hw⟩,rfl⟩
  · rintro ⟨c,hc⟩
    rw [encodeSharp, encodeAnswer_injective.eq_iff] at hc
    subst x
    cases c with
    | inl z => exact z.2
    | inr d => exact ⟨d.1.2.1,d.2⟩

theorem certified (k : ℕ) : ∃ p : Polynomial ℕ, ∀ (D : Shape k) (b : Fin k → ℚ)
    (x : Answer k), IsUnit D.det → ∃ ok t, run D b x = some (ok,t) ∧
      (ok = true ↔ ∃ c : FromReduction.Cert (E D b), encodeAnswer x = encodeSharp c) ∧
      t ≤ p.eval (rational_linear_system_encoding_size D b + (encodeAnswer x).length) := by
  obtain ⟨p,hp⟩ := WordPointCost.certified
  obtain ⟨q,hq⟩ := WordDirection.displacement k
  refine ⟨p+q,?_⟩
  intro D b x hd
  rw [eval_add]
  cases x with
  | inl z =>
    obtain ⟨t,ht,hb⟩ := hp D b z
    refine ⟨_,t,ht,?_,(hb.trans (evalMono p ?_)).trans (Nat.le_add_right _ _)⟩
    · rw [← represents]
      exact PointTest.check_iff _ _ _
    · rw [PointTest.inputSize, encodeAnswer, List.length_cons, RestoreSize.vector_bits]
      omega
  | inr d =>
    obtain ⟨t,ht,hb⟩ := hq D d hd
    refine ⟨_,t,ht,?_,(hb.trans (evalMono q ?_)).trans (Nat.le_add_left _ _)⟩
    · rw [← represents,Bool.and_eq_true,decide_eq_true_eq,WidthFourth.exact_width D b d hd]
      rfl
    · rw [WidthEnergy.size, rational_linear_system_encoding_size, encodeAnswer,
        List.length_cons, RestoreSize.vector_bits]
      omega

end FlatnessBits.WordSharp
