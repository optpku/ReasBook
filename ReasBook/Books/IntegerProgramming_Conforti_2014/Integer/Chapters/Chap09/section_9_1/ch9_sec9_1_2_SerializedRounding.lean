/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FlagRounding
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SerializedDomain

/-! Feed the original word into the row check and account for the actual
calls of the serialized domain test. The output and candidate count are
preserved. Host assembly and control remain outside the subtotal. -/
namespace FlatnessBits.SerializedRounding
open Polynomial FrameRounding

def run (xs : Bits) : Option (Option (Bits × ℕ) × ℕ) := do
  let (a,u) ← CanonicalInput.decode xs
  let (ok,t) ← SerializedDomain.check a.A a.b xs
  if !ok then return (none,u+t)
  let (y,c,r) ← NormalizedRounding.solve a.A a.b
  return (some (y,c),u+t+r)

theorem replaces (s : SystemReader.Input) (u v : ℕ)
    (hu : CanonicalInput.decode s.encode = some (s, u))
    (hv : SerializedDomain.check s.A s.b s.encode = some (DomainTest.check s.A s.b, v)) :
    run s.encode = (NormalizedRounding.run s.encode).map
      (fun z ↦ (z.1,z.2 - ReducedDomain.cost s.A s.b + v)) := by
  simp only [run,NormalizedRounding.run,hu,Option.bind_eq_bind,Option.bind_some,hv,
    ReducedDomain.execution]
  cases DomainTest.check s.A s.b with
  | false => simp
  | true =>
    cases NormalizedRounding.solve s.A s.b with
    | none => rfl
    | some out =>
      obtain ⟨y,c,t⟩ := out
      simp only [Bool.not_true,Bool.false_eq_true,if_false,Option.bind_some,Option.pure_def,
        Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
      omega

theorem agrees (xs : Bits) :
    (run xs).map Prod.fst = (NormalizedRounding.run xs).map Prod.fst := by
  cases he : CanonicalInput.decode xs with
  | none => simp [run,NormalizedRounding.run,he]
  | some z =>
    obtain ⟨s,u⟩ := z
    obtain ⟨_,hp⟩ := SerializedDomain.certified s.n
    obtain ⟨v,hv,_⟩ := hp s.A s.b
    have hx := CanonicalInput.sound _ _ _ he
    subst xs
    rw [replaces s u v he hv,Option.map_map]
    rfl

theorem malformed (xs : Bits) : run xs = none ↔ SystemReader.decode xs = none := by
  rw [← Option.map_eq_none_iff (f := Prod.fst),agrees,NormalizedRounding.agrees,
    ReducedRounding.agrees,Option.map_eq_none_iff,FrameInput.malformed]

theorem textbook (d : ℕ) : ∃ (p : Polynomial ℕ) (k : ℕ), ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    ∃ ans t, run (system U v) = some (ans,t) ∧
      t + ans.elim 0 (fun z ↦ z.1.length) ≤ p.eval (rational_linear_system_encoding_size U v) ∧
      match ans with
      | none => ¬ ((interior (rational_matrix_polyhedron U v)).Nonempty ∧
          IsCompact (rational_matrix_polyhedron U v))
      | some (y,c) => Valid U v y ∧ c ≤ k := by
  obtain ⟨p,k,hp⟩ := NormalizedRounding.textbook d
  obtain ⟨q,hq⟩ := SerializedDomain.certified d
  refine ⟨p+q.comp (5*X+C (2*d.size+2)),k,?_⟩
  intro r U v
  obtain ⟨ans,t,ht,hb,hs⟩ := hp U v
  obtain ⟨w,hw,hc⟩ := hq U v
  obtain ⟨_,hu⟩ := CanonicalInput.encoded
  obtain ⟨u,he,_⟩ := hu ⟨r,d,U,v⟩
  have hm := replaces ⟨r,d,U,v⟩ u w he hw
  simp only [SystemReader.Input.encode,ht,Option.map_some] at hm
  refine ⟨ans,_,hm,?_,hs⟩
  rw [eval_add,eval_comp]
  have hl := (size_bounds U v).2
  simp only [eval_add,eval_mul,eval_X,eval_C,eval_ofNat]
  have hv := hc.trans (evalMono q hl)
  rw [Nat.add_assoc (5*rational_linear_system_encoding_size U v)] at hv
  omega

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)


theorem same_result (xs : Bits) (ans : Option (Bits × ℕ)) :
    (∃ t, run xs = some (ans, t)) ↔ (∃ u, FlagRounding.run xs = some (ans, u)) := by
  have he := (agrees xs).trans (FlagRounding.agrees xs).symm
  have aux (x : Option (Option (Bits × ℕ) × ℕ)) :
      (∃ t, x = some (ans, t)) ↔ x.map Prod.fst = some ans := by
    rcases x with _ | ⟨a,t⟩ <;> simp
  rw [aux,aux,he]

theorem accepts :
    (∃ y c t, run (system A b) = some (some (y,c),t)) ↔
      (interior (rational_matrix_polyhedron A b)).Nonempty ∧
      IsCompact (rational_matrix_polyhedron A b) := by
  simp_rw [same_result]
  exact FlagRounding.accepts A b

theorem sound {y : Bits} {c t : ℕ} (h : run (system A b) = some (some (y, c), t)) :
    Valid A b y := by
  obtain ⟨_,hu⟩ := (same_result _ _).mp ⟨t,h⟩
  exact FlagRounding.sound A b hu

end FlatnessBits.SerializedRounding
