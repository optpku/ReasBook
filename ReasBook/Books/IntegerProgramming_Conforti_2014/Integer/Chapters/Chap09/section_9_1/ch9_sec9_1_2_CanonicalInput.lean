/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedInput
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CanonicalStacks
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_InputEquality

/-! Re-emit the parsed system and test every bit, including the end of input.
Only instructions in the component programs are included in the subtotal. -/
namespace FlatnessBits.CanonicalInput
open Polynomial

def decode (xs : Bits) : Option (SystemReader.Input × ℕ) := do
  let (copy,kept,d) ← CanonicalStacks.copy xs
  let (s,_,t) ← PolyReader.parse ReducedInput.fraction copy
  let (ys,u) := QueueSystem.emit s
  let (ok,v) ← CanonicalStacks.check ys kept
  if ok then some (s,d+t+u+v) else none

theorem execution (s : SystemReader.Input) {t : ℕ}
    (h : PolyReader.parse ReducedInput.fraction s.encode = some (s, [], t)) :
    decode s.encode = some (s,5*s.encode.length+3+t+
      (QueueSystem.emit s).2+(2*s.encode.length+4)) := by
  obtain ⟨u,hu,_⟩ := QueueSystem.certified s
  obtain ⟨v,hv,_,he⟩ := CanonicalStacks.checked s.encode s.encode
  rw [he rfl] at hv
  simp [decode,CanonicalStacks.copied,h,hu,hv]

theorem encoded : ∃ p : Polynomial ℕ, ∀ s : SystemReader.Input,
    ∃ t, decode s.encode = some (s,t) ∧ t ≤ p.eval s.encode.length := by
  refine ⟨(5*X+3)+(2*X+X*ReducedInput.limit)+QueueSystem.budget+(2*X+4),?_⟩
  intro s
  obtain ⟨t,ht,hb⟩ := PolyReader.parse_spec ReducedInput.fraction ReducedInput.limit
    ReducedInput.polynomial s []
  rw [List.append_nil] at ht
  obtain ⟨u,hu,hu'⟩ := QueueSystem.certified s
  refine ⟨_,execution s ht,?_⟩
  rw [hu,eval_add,eval_add,eval_add,eval_add (p := 5*X),eval_add (p := 2*X) (q := 4)]
  simp only [eval_mul,eval_X,eval_ofNat]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hb _) hu') le_rfl

theorem sound (xs : Bits) (s : SystemReader.Input) (t : ℕ)
    (h : decode xs = some (s, t)) : xs = s.encode := by
  cases he : PolyReader.parse ReducedInput.fraction xs with
  | none => simp [decode,CanonicalStacks.copied,he] at h
  | some z =>
    obtain ⟨a,tail,c⟩ := z
    obtain ⟨u,hu,_⟩ := QueueSystem.certified a
    obtain ⟨v,hv,_,_⟩ := CanonicalStacks.checked a.encode xs
    by_cases ha : a.encode = xs
    · subst xs
      have hx : a = s ∧ 5*a.encode.length+3+c+u+v = t := by
        simpa [decode,CanonicalStacks.copied,he,hu,hv] using h
      rw [hx.1]
    · simp [decode,CanonicalStacks.copied,he,hu,hv,ha] at h

theorem agrees (xs : Bits) : (decode xs).map Prod.fst = SystemReader.decode xs := by
  cases h : SystemReader.decode xs with
  | none =>
    cases e : decode xs with
    | none => rfl
    | some z =>
      obtain ⟨s,t⟩ := z
      rw [sound xs s t e,SystemReader.decode_encode] at h
      contradiction
  | some s =>
    obtain ⟨p,hp⟩ := encoded
    obtain ⟨t,ht,_⟩ := hp s
    rw [(SystemReader.decode_iff xs s).mp h,ht]
    rfl

end FlatnessBits.CanonicalInput
