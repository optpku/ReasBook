/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordSharp
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPostBits

/-! Independently recheck the computed answer before emitting it. The
safety statement only needs a nonsingular shape. An unsuitable pair of
matrices may be rejected, without a conclusion about feasibility. -/
namespace FlatnessBits.WordGuard
open Columns Polynomial FlatnessGeometry
variable {n : ℕ} (C : Shape n) (a : Fin n → ℚ) (U V : ZMatrix n)

def run : Option (Option Bits × ℕ) := do
  let (x,t) ← WordPost.run C a U V
  let (ok,u) ← WordSharp.run C a x
  if ok then
    let (w,v) := RoutineRun.attach [] (encodeAnswer x)
    return (some w,t+u+v)
  else return (none,t+u)

theorem trace (hd : IsUnit C.det) {w : Bits} {t : ℕ} (h : run C a U V = some (some w, t)) :
    w.length < t ∧ ∃ c : FromReduction.Cert (E C a), w = encodeSharp c := by
  obtain ⟨_,hp⟩ := WordPost.certified
  obtain ⟨_,hq⟩ := WordSharp.certified n
  obtain ⟨r,hr,_⟩ := hp C a U V
  obtain ⟨ok,u,hu,hc,_⟩ := hq C a (FromReduction.solve C a U V) hd
  cases ok with
  | false => simp [run,hr,hu] at h
  | true =>
    have he : encodeAnswer (FromReduction.solve C a U V) = w ∧
        r+u+(2*(encodeAnswer (FromReduction.solve C a U V)).length+2) = t := by
      simpa [run,hr,hu,RoutineRun.attached] using h
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨by omega,hc.mp rfl⟩

noncomputable def out : Polynomial ℕ := 2*(WordRoundPoint.output + X)+1

theorem answer_size :
    (encodeAnswer (FromReduction.solve C a U V)).length ≤ out.eval (WordPost.size C a U V) := by
  let s := WordPost.size C a U V
  have ha : EncodingSize.rationalVector a ≤ s := by
    unfold s WordPost.size rational_linear_system_encoding_size
    omega
  have hu : RestoreSize.matrixSize U ≤ s := by unfold s WordPost.size; omega
  have hv : RestoreSize.matrixSize V ≤ s := Nat.le_add_left _ _
  have hz := (WordRoundPoint.lengths a U V ha hu hv).2
  apply (AnswerSize.output_bits a U V C).trans
  change _ ≤ out.eval s
  simp only [out,eval_add,eval_mul,eval_X,eval_ofNat,eval_one]
  omega

theorem certified (k : ℕ) : ∃ p : Polynomial ℕ, ∀ (D : Shape k) (b : Fin k → ℚ)
    (M N : ZMatrix k), IsUnit D.det → ∃ ans t, run D b M N = some (ans,t) ∧
      (ans = some (encodeAnswer (FromReduction.solve D b M N)) ↔
        WordSharp.Valid D b (FromReduction.solve D b M N)) ∧ t ≤ p.eval (WordPost.size D b M N) := by
  obtain ⟨p,hp⟩ := WordPost.certified
  obtain ⟨q,hq⟩ := WordSharp.certified k
  refine ⟨p + q.comp (X+out) + (2*out+2),?_⟩
  intro D b M N hd
  obtain ⟨t,ht,ht'⟩ := hp D b M N
  obtain ⟨ok,u,hu,hc,hu'⟩ := hq D b (FromReduction.solve D b M N) hd
  rw [← WordSharp.represents] at hc
  have hw := answer_size D b M N
  have hs : rational_linear_system_encoding_size D b ≤ WordPost.size D b M N := by
    unfold WordPost.size
    omega
  have htu := Nat.add_le_add ht' (hu'.trans (evalMono q (Nat.add_le_add hs hw)))
  simp only [eval_add,eval_mul,eval_comp,eval_X,eval_ofNat]
  cases ok with
  | false =>
    refine ⟨none,t+u,?_,?_,htu.trans (Nat.le_add_right _ _)⟩
    · simp [run,ht,hu]
    · simp [← hc]
  | true =>
    refine ⟨some (encodeAnswer (FromReduction.solve D b M N)),
      t+u+(2*(encodeAnswer (FromReduction.solve D b M N)).length+2),?_,?_,?_⟩
    · simp [run,ht,hu,RoutineRun.attached]
    · simp [← hc]
    · exact Nat.add_le_add htu (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hw) _)

theorem all_centers (k : ℕ) : ∃ p : Polynomial ℕ, ∀ D : Shape k, IsUnit D.det →
    ∃ M N : ZMatrix k, ∀ b : Fin k → ℚ, ∃ (c : FromReduction.Cert (E D b)) (t : ℕ),
      run D b M N = some (some (encodeSharp c),t) ∧ (encodeSharp c).length < t ∧
      t ≤ p.eval (rational_linear_system_encoding_size D b) := by
  obtain ⟨p,hp⟩ := certified k
  refine ⟨p.comp WordPostBits.budget,?_⟩
  intro D hd
  obtain ⟨_,_,N,M,_,_,_,_,_,_,hl,hr,hb,hs⟩ :=
    FromReduction.all_centers (⟨D,hd⟩ : RationalBasis k)
  refine ⟨M,N,fun b ↦ ?_⟩
  obtain ⟨c,hc⟩ := hs b
  obtain ⟨ans,t,he,ha,ht⟩ := hp D b M N hd
  have ok := ha.mpr ((WordSharp.represents _ _ _).mpr ⟨c,hc⟩)
  change encodeAnswer (FromReduction.solve D b M N) = encodeSharp c at hc
  rw [ok,hc] at he
  refine ⟨c,t,he,(trace _ _ _ _ hd he).1,?_⟩
  rw [eval_comp]
  exact ht.trans (evalMono _ (WordPostBits.original D b M N hd hl hr hb))

end FlatnessBits.WordGuard
