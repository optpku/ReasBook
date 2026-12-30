/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedOutput
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CanonicalInput

/-! Input reduction, exact canonicality test, domain check and rounding with
reduced inverse and direct output. Bounds cover component instructions and
output length for fixed dimension. Host orchestration is outside the sum. -/
namespace FlatnessBits.ReducedRounding
open Polynomial FrameRounding
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def run (xs : Bits) : Option (Option (Bits × ℕ) × ℕ) := do
  let (a,u) ← CanonicalInput.decode xs
  let (ok,t) ← WordDomain.check a.A a.b
  if !ok then return (none,u+t)
  let (y,c,r) ← ReducedOutput.run a.A a.b
  return (some (y,c),u+t+r)

theorem certified (d : ℕ) : ∃ (p : Polynomial ℕ) (k : ℕ), ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    ∃ ans t, run (system U v) = some (ans,t) ∧
      t + ans.elim 0 (fun z ↦ z.1.length) ≤ p.eval (system U v).length ∧
      (∃ old, FrameRounding.run (system U v) = some (ans,old)) ∧
      match ans with
      | none => ¬ ((interior (rational_matrix_polyhedron U v)).Nonempty ∧
          IsCompact (rational_matrix_polyhedron U v))
      | some (y,c) => Valid U v y ∧ c ≤ k := by
  obtain ⟨f,k,hf⟩ := ReducedOutput.polynomial d
  obtain ⟨g,hg⟩ := WordDomain.polynomial d
  obtain ⟨p,hp⟩ := CanonicalInput.encoded
  refine ⟨p+g+f.comp (C d+X),k,?_⟩
  intro r U v
  obtain ⟨u,hu,hu'⟩ := hp ⟨r,d,U,v⟩
  change CanonicalInput.decode (system U v) = some (⟨r,d,U,v⟩,u) at hu
  have he : SystemReader.decode (system U v) = some ⟨r,d,U,v⟩ :=
    SystemReader.decode_encode ⟨r,d,U,v⟩
  have hbound : u + WordDomain.cost U v ≤ p.eval (system U v).length +
      g.eval (system U v).length := Nat.add_le_add hu' (hg U v)
  simp only [run,hu,FrameRounding.run,he,Option.bind_eq_bind,Option.bind_some,
    WordDomain.execution,eval_add,eval_comp,eval_X,eval_C]
  cases h : DomainTest.check U v with
  | false =>
    exact ⟨none,_,rfl,Nat.add_le_add hbound (Nat.zero_le _),⟨_,rfl⟩,
      fun hh ↦ Bool.false_ne_true (h.symm.trans ((DomainTest.check_iff U v).mpr hh))⟩
  | true =>
    obtain ⟨hi,hc⟩ := (DomainTest.check_iff U v).mp h
    obtain ⟨y,c,t,hs,hv,hk,ht,z,hz⟩ := hf U v hi hc
    refine ⟨some (y,c),u+WordDomain.cost U v+t,?_,?_,⟨WordDomain.cost U v+z,?_⟩,hv,hk⟩
    · rw [hs]
      rfl
    · rw [Nat.add_assoc (u + WordDomain.cost U v)]
      exact Nat.add_le_add hbound (ht.trans (evalMono f
        (Nat.add_le_add_left (size_bounds U v).1 d)))
    · rw [hz]
      rfl

theorem agrees (xs : Bits) :
    (run xs).map Prod.fst = (FrameInput.run xs).map Prod.fst := by
  cases h : SystemReader.decode xs with
  | none =>
    have hz := CanonicalInput.agrees xs
    rw [h] at hz
    rw [(FrameInput.malformed xs).mpr h]
    cases e : CanonicalInput.decode xs with
    | none => simp [run,e]
    | some z => simp [e] at hz
  | some s =>
    obtain ⟨p,k,hp⟩ := certified s.n
    obtain ⟨a,t,ht,_,⟨z,hz⟩,_⟩ := hp s.A s.b
    obtain ⟨u,_,hu⟩ := FrameInput.steps s.A s.b
    rw [(SystemReader.decode_iff xs s).mp h,SystemReader.Input.encode,ht,hu,hz]
    rfl

theorem textbook (d : ℕ) : ∃ (p : Polynomial ℕ) (k : ℕ), ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    ∃ ans t, run (system U v) = some (ans,t) ∧
      t + ans.elim 0 (fun z ↦ z.1.length) ≤ p.eval (rational_linear_system_encoding_size U v) ∧
      match ans with
      | none => ¬ ((interior (rational_matrix_polyhedron U v)).Nonempty ∧
          IsCompact (rational_matrix_polyhedron U v))
      | some (y,c) => Valid U v y ∧ c ≤ k := by
  obtain ⟨p,k,hp⟩ := certified d
  refine ⟨p.comp (5*X+C (2*d.size+2)),k,?_⟩
  intro r U v
  obtain ⟨a,t,he,ht,_,hv⟩ := hp U v
  refine ⟨a,t,he,?_,hv⟩
  rw [eval_comp]
  apply ht.trans
  apply evalMono
  simpa only [eval_add,eval_mul,eval_ofNat,eval_X,eval_C,add_assoc] using (size_bounds U v).2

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

end FlatnessBits.ReducedRounding
