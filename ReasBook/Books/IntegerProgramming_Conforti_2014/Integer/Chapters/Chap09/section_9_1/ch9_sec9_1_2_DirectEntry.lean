/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectInitial
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerEntry

namespace FlatnessBits.DirectEntry
open SystemReader LiftPath DescentResult Polynomial
variable {k : ℕ}

def core (s : Input) (xs : Bits) (hx : xs = s.encode) : Option (Result s.n × ℕ) := do
  let (a,u) ← DirectInitial.initial s.A s.b xs hx
  finish a u

theorem transfer (s : Input) {e : Result s.n} {t : ℕ}
    (h : MarkerEntry.core s s.encode = some (e,t)) :
    ∃ v, core s s.encode rfl = some (e,v) ∧ v ≤ 16*t := by
  rw [MarkerEntry.core] at h
  obtain ⟨⟨a,u⟩,ha,hf⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,hv,hb⟩ := DirectInitial.transfer s.A s.b ha
  have shift (j : ℕ) : finish a j = (finish a 0).map (fun z ↦ (z.1,j+z.2)) :=
    MarkerEntry.add_time a j 0
  change finish a u = _ at hf
  rw [shift] at hf
  simp only [core,Input.encode,hv,Option.bind_eq_bind,Option.bind_some]
  rw [shift v]
  cases he : finish a 0 with
  | none => rw [he] at hf; contradiction
  | some z =>
    obtain ⟨r,w⟩ := z
    rw [he] at hf
    cases hf
    exact ⟨v+w,rfl,by omega⟩

theorem total (s : Input) : ∃ (e : Result s.n) (t : ℕ),
    MarkerEntry.core s s.encode = some (e,t) := by
  obtain ⟨_,hp⟩ := CanonicalInput.encoded
  obtain ⟨u,hu,_⟩ := hp s
  obtain ⟨_,hq⟩ := SwapDescent.textbook s.n
  obtain ⟨r,v,hv,_⟩ := hq s.A s.b
  change SwapDescent.run s.encode = _ at hv
  rw [MarkerEntry.old s hu] at hv
  cases he : MarkerEntry.core s s.encode with
  | none => rw [he] at hv; contradiction
  | some z => exact ⟨z.1,z.2,rfl⟩

theorem legal (s : Input) (xs : Bits) (hx : xs = s.encode)
    {e : Result s.n} {u : ℕ} (he : core s xs hx = some (e,u)) : MarkerSearch.Prepared e := by
  subst xs
  obtain ⟨r,t,hr⟩ := total s
  obtain ⟨v,hv,_⟩ := transfer s hr
  rw [hv] at he
  cases he
  exact MarkerEntry.legal s _ rfl hr

def continueWith (s : Input) (xs : Bits) (hx : xs = s.encode) : Option (Bits × ℕ) :=
  match h : core s xs hx with
  | none => none
  | some (e,t) => do
    let (a,u) ← MarkerSearch.resume e (legal s xs hx h)
    let (ys,w) := WireWriter.witness a
    return (ys,t+u+w)

theorem follows (s : Input) {y : Bits} {t : ℕ}
    (h : MarkerEntry.continueWith s s.encode rfl = some (y,t)) :
    ∃ v, continueWith s s.encode rfl = some (y,v) ∧ y.length < v ∧ v ≤ 16*t := by
  obtain ⟨r,j,hr⟩ := total s
  obtain ⟨v,hv,hb⟩ := transfer s hr
  rw [MarkerEntry.continueWith] at h
  split at h
  · contradiction
  · rename_i e i he
    rw [hr] at he
    cases he
    obtain ⟨⟨a,u⟩,hu,hout⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,hl,_⟩ := QueueWitness.written a
    simp only [WireWriter.witness_eq,hw,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hout
    obtain ⟨rfl,rfl⟩ := hout
    refine ⟨v+u+w,?_,by omega,by omega⟩
    rw [continueWith]
    split
    · rename_i h0
      rw [hv] at h0
      contradiction
    · rename_i b t' h0
      rw [hv] at h0
      cases h0
      simp only [hu,Option.bind_eq_bind,Option.bind_some,WireWriter.witness_eq,hw,Option.pure_def]

def run (k : ℕ) (xs : Bits) (h : MarkerHeader.Encoded k xs) : Option (Bits × ℕ) :=
  let z := DirectHeader.systemInput k xs h
  (continueWith z.1 xs (by
    obtain ⟨s,rfl,hs⟩ := h
    simp only [z,DirectHeader.decoded s k hs])).map (fun a ↦ (a.1,z.2+a.2))

theorem refines (s : Input) (hs : s.n ≤ k) {y : Bits} {t : ℕ}
    (he : MarkerEntry.run k s.encode ⟨s,rfl,hs⟩ = some (y,t)) :
    ∃ v, run k s.encode ⟨s,rfl,hs⟩ = some (y,v) ∧ y.length < v ∧ v ≤ 16*t := by
  simp only [MarkerEntry.run,DirectHeader.decoded s k hs] at he
  cases hc : MarkerEntry.continueWith s s.encode rfl with
  | none => rw [hc] at he; contradiction
  | some z =>
    obtain ⟨a,w⟩ := z
    rw [hc] at he
    cases he
    obtain ⟨v,hv,hl,hb⟩ := follows s hc
    refine ⟨MarkerHeader.cost s+v,?_,hl.trans_le (Nat.le_add_left _ _),by dsimp only; omega⟩
    simp only [run,DirectHeader.decoded s k hs,hv,Option.map_some]

theorem certified (k : ℕ) :
    ∃ f : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ a t, run k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ = some (TapeReplay.encode a,t) ∧
      TapeEnd.valid A b a ∧ (TapeReplay.encode a).length < t ∧
      t + (TapeReplay.encode a).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := MarkerEntry.certified k
  refine ⟨16*p,?_⟩
  intro m A b
  obtain ⟨a,t,ht,hv,_,hb⟩ := hp A b
  obtain ⟨v,he,hl,hd⟩ := refines (k := k) ⟨m,k,A,b⟩ le_rfl ht
  refine ⟨a,v,he,hv,hl,?_⟩
  rw [eval_mul,eval_ofNat]
  omega

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem negative_iff :
    (∃ t, run n (system A b) ⟨⟨m,n,A,b⟩,rfl,le_rfl⟩ = some ([true],t)) ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b) := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨a,t,ht,ha,_⟩ := hp A b
  cases a with
  | none => exact iff_of_true ⟨t,ht⟩ ha
  | some x =>
    have hf : contains_integral_point (rational_matrix_polyhedron A b) :=
      contains_integral_point_iff.mpr ⟨x,ha⟩
    simp [ht,TapeReplay.encode,hf]

theorem witness (hf : contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃! z : Fin n → ℤ, Int.cast ∘ z ∈ rational_matrix_polyhedron A b ∧
      ∃ t, run n (system A b) ⟨⟨m,n,A,b⟩,rfl,le_rfl⟩ = some (false :: vector z,t) := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨a,t,ht,ha,_⟩ := hp A b
  cases a with
  | none => exact ((negative_iff A b).mp ⟨t,ht⟩ hf).elim
  | some x =>
    refine ⟨x,⟨ha,t,ht⟩,?_⟩
    rintro z ⟨_,u,hu⟩
    exact vector_injective (List.cons.inj (Prod.mk.inj (Option.some.inj
      (hu.symm.trans ht))).1).2

end FlatnessBits.DirectEntry
