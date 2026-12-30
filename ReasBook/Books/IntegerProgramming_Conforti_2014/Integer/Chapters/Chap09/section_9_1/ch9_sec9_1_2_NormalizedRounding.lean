/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_NormalizedSearch
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedRounding

/-! The input, normalized search and final transport all use reduced
rational arithmetic. The subtotal excludes host control and data movement. -/
namespace FlatnessBits.NormalizedRounding
open Polynomial ReductionBudget FrameRounding
open ReducedSearch (replaceCost)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def solve : Option (Bits × ℕ × ℕ) := do
  let ((B,u),(D,a),c,t) ← NormalizedSearch.run A b
  let (W,r) ← ReducedInverse.run B
  let (y,s) ← EmitExpression.back B W u D a
  return (y,c,t+r+s)

theorem solve_spec (y : Bits) (c t : ℕ) (h : ReducedOutput.run A b = some (y, c, t)) :
    ∃ v, solve A b = some (y,c,v) ∧ Covers v t := by
  cases h₀ : ReducedSearch.run A b with
  | none => simp [ReducedOutput.run,h₀] at h
  | some z =>
    obtain ⟨⟨B,u⟩,⟨D,a⟩,j,s⟩ := z
    obtain ⟨s',hs,hc⟩ := NormalizedSearch.simulate A b _ _ _ _ h₀
    cases hw : ReducedInverse.run B with
    | none => simp [ReducedOutput.run,h₀,hw] at h
    | some z =>
      obtain ⟨W,r⟩ := z
      cases he : EmitExpression.back B W u D a with
      | none => simp [ReducedOutput.run,h₀,hw,he] at h
      | some z =>
        obtain ⟨ys,l⟩ := z
        simp only [ReducedOutput.run,h₀,hw,he,Option.bind_eq_bind,Option.bind_some,
          Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact ⟨s'+r+l,by simp [solve,hs,hw,he],plus (plus hc (replaceCost r)) (replaceCost l)⟩

def run (xs : Bits) : Option (Option (Bits × ℕ) × ℕ) := do
  let (a,u) ← CanonicalInput.decode xs
  let (ok,t) ← ReducedDomain.check a.A a.b
  if !ok then return (none,u+t)
  let (y,c,r) ← solve a.A a.b
  return (some (y,c),u+t+r)

theorem simulate (xs : Bits) (ans : Option (Bits × ℕ)) (t : ℕ)
    (h : ReducedRounding.run xs = some (ans, t)) :
    ∃ v, run xs = some (ans,v) ∧ Covers v t := by
  cases he : CanonicalInput.decode xs with
  | none => simp [ReducedRounding.run,he] at h
  | some z =>
    obtain ⟨a,u⟩ := z
    have hc := plus (replaceCost u) (ReducedDomain.covers a.A a.b)
    simp only [ReducedRounding.run,he,Option.bind_eq_bind,Option.bind_some,
      WordDomain.execution] at h
    simp only [run,he,Option.bind_eq_bind,Option.bind_some,ReducedDomain.execution]
    cases hg : DomainTest.check a.A a.b with
    | false =>
      simp only [hg,Bool.not_false,if_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨_,rfl,hc⟩
    | true =>
      cases hs : ReducedOutput.run a.A a.b with
      | none => simp [hg,hs] at h
      | some z =>
        obtain ⟨y,j,s⟩ := z
        obtain ⟨v,hv,hb⟩ := solve_spec a.A a.b y j s hs
        simp only [hg,Bool.not_true,Bool.false_eq_true,if_false,hs,Option.bind_some,
          Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨_,by simp [hv],plus hc hb⟩

theorem agrees (xs : Bits) :
    (run xs).map Prod.fst = (ReducedRounding.run xs).map Prod.fst := by
  cases h : ReducedRounding.run xs with
  | none =>
    have hx : SystemReader.decode xs = none := by
      have he := ReducedRounding.agrees xs
      rw [h] at he
      exact (FrameInput.malformed xs).mp (Option.map_eq_none_iff.mp he.symm)
    have hd := CanonicalInput.agrees xs
    rw [hx] at hd
    simp [run,Option.map_eq_none_iff.mp hd]
  | some z =>
    obtain ⟨ans,t⟩ := z
    obtain ⟨v,hv,_⟩ := simulate xs ans t h
    rw [hv]
    rfl

theorem textbook (d : ℕ) : ∃ (p : Polynomial ℕ) (k : ℕ), ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    ∃ ans t, run (system U v) = some (ans,t) ∧
      t + ans.elim 0 (fun z ↦ z.1.length) ≤ p.eval (rational_linear_system_encoding_size U v) ∧
      match ans with
      | none => ¬ ((interior (rational_matrix_polyhedron U v)).Nonempty ∧
          IsCompact (rational_matrix_polyhedron U v))
      | some (y,c) => Valid U v y ∧ c ≤ k := by
  obtain ⟨p,k,hp⟩ := ReducedRounding.textbook d
  refine ⟨transform p,k,?_⟩
  intro r U v
  obtain ⟨ans,t,ht,hb,hs⟩ := hp U v
  obtain ⟨l,hl,ha⟩ := simulate _ _ _ ht
  exact ⟨ans,l,hl,transfer ha hb,hs⟩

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

end FlatnessBits.NormalizedRounding
