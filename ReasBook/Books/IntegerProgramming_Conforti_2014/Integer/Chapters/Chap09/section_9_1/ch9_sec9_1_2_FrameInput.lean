/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameRounding
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReadSystem

/-! Initial decoding by digit programs, then normalized rounding and
transport back to the original variables. Only the explicitly executed
digit and arithmetic programs contribute to the instruction subtotal. -/
namespace FlatnessBits.FrameInput
open Polynomial FrameRounding
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def run (xs : Bits) : Option (Option (Bits × ℕ) × ℕ) := do
  let (a,u) ← ReadSystem.decode xs
  let (ok,t) ← WordDomain.check a.A a.b
  if !ok then return (none,u+t)
  let (y,c,r) ← solve a.A a.b
  return (some (y,c),u+(t+r))

theorem steps :
    ∃ u, u ≤ 2*(system A b).length ∧
      run (system A b) = (FrameRounding.run (system A b)).map (fun p ↦ (p.1,u+p.2)) := by
  let s : SystemReader.Input := ⟨m,n,A,b⟩
  obtain ⟨u,he,hu⟩ := ReadSystem.encoded s
  have hf := SystemReader.decode_encode s
  refine ⟨u,hu,?_⟩
  change run s.encode = (FrameRounding.run s.encode).map _
  rw [run,FrameRounding.run,he,hf]
  simp only [Option.bind_eq_bind,Option.bind_some,WordDomain.execution]
  split
  · rfl
  · cases solve s.A s.b <;> rfl

theorem malformed (xs : Bits) :
    run xs = none ↔ SystemReader.decode xs = none := by
  cases h : SystemReader.decode xs with
  | none =>
    cases e : ReadSystem.decode xs with
    | none => simp [run,e]
    | some a =>
      obtain ⟨s,t⟩ := a
      have he := (ReadSystem.sound xs s t e).1
      exact False.elim (by rw [he,SystemReader.decode_encode] at h; contradiction)
  | some s =>
    obtain ⟨p,k,hp⟩ := FrameRounding.certified s.n
    obtain ⟨a,t,ht,_⟩ := hp s.A s.b
    obtain ⟨u,_,hu⟩ := steps s.A s.b
    rw [(SystemReader.decode_iff xs s).mp h,SystemReader.Input.encode,hu,ht]
    simp

theorem textbook (d : ℕ) : ∃ (p : Polynomial ℕ) (k : ℕ), ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    ∃ ans t, run (system U v) = some (ans,t) ∧
      t + ans.elim 0 (fun z ↦ z.1.length) ≤ p.eval (rational_linear_system_encoding_size U v) ∧
      match ans with
      | none => ¬ ((interior (rational_matrix_polyhedron U v)).Nonempty ∧
          IsCompact (rational_matrix_polyhedron U v))
      | some (y,c) => Valid U v y ∧ c ≤ k := by
  obtain ⟨p,k,hp⟩ := FrameRounding.certified d
  refine ⟨(2*X+p).comp (5*X+C (2*d.size+2)),k,?_⟩
  intro r U v
  obtain ⟨a,t,he,ht,hv⟩ := hp U v
  obtain ⟨u,hu,hs⟩ := steps U v
  refine ⟨a,u+t,by rw [hs,he]; rfl,?_,hv⟩
  rw [Nat.add_assoc,eval_comp]
  refine (Nat.add_le_add hu ht).trans ?_
  have h := evalMono (2*X+p) (size_bounds U v).2
  rw [eval_add,eval_mul,eval_ofNat,eval_X] at h
  simp only [eval_add,eval_mul,eval_ofNat,eval_X,eval_C,add_assoc] at h ⊢
  exact h

theorem accepts :
    (∃ y c t, run (system A b) = some (some (y,c),t)) ↔
      (interior (rational_matrix_polyhedron A b)).Nonempty ∧
      IsCompact (rational_matrix_polyhedron A b) := by
  obtain ⟨p,k,hp⟩ := textbook n
  obtain ⟨a,t,he,_,ha⟩ := hp A b
  rw [he]
  cases a with
  | none => simp [show ¬ _ from ha]
  | some a =>
    obtain ⟨y,c⟩ := a
    obtain ⟨⟨C,q,hC,hi,ho,_⟩,_⟩ := ha
    have h := (ExactRounding.domain A b).mp
      ⟨C,q,(ExactRounding.check_iff _ _ _ _).mpr ⟨hC,hi,ho⟩⟩
    exact iff_of_true ⟨y,c,t,rfl⟩ h

theorem sound {y : Bits} {c t : ℕ} (h : run (system A b) = some (some (y, c), t)) :
    Valid A b y := by
  obtain ⟨p,k,hp⟩ := textbook n
  obtain ⟨a,s,he,_,ha⟩ := hp A b
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans he))
  exact ha.1

end FlatnessBits.FrameInput
