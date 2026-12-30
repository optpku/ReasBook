/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerSearch

namespace FlatnessBits.MarkerEntry
open SystemReader LiftPath DescentResult Polynomial
variable {k : ℕ}

theorem add_time {n : ℕ} (a : LiftPath.Answer n) (t u : ℕ) :
    finish a (t+u) = (finish a u).map (fun z ↦ (z.1,t+z.2)) := by
  cases a with
  | none => rfl
  | some r =>
    simp only [finish]
    split
    · cases r.path.replay 0 <;> simp [Nat.add_assoc]
    · rfl

def core (s : Input) (xs : Bits) : Option (Result s.n × ℕ) := do
  let (a,u) ← SwapDescent.initial s.A s.b xs
  finish a u

theorem old (s : Input) {u : ℕ} (hc : CanonicalInput.decode s.encode = some (s,u)) :
    SwapDescent.run s.encode = (core s s.encode).map
      (fun z ↦ (⟨s.n,z.1⟩,u+z.2)) := by
  simp only [SwapDescent.run,hc,Option.bind_eq_bind,Option.bind_some,core]
  cases SwapDescent.initial s.A s.b s.encode with
  | none => rfl
  | some z =>
    obtain ⟨a,v⟩ := z
    simp only [Option.bind_some,add_time a u v]
    cases finish a v <;> rfl

theorem legal (s : Input) (xs : Bits) (hx : xs = s.encode)
    {e : Result s.n} {u : ℕ} (he : core s xs = some (e,u)) : MarkerSearch.Prepared e := by
  subst xs
  obtain ⟨_,hp⟩ := CanonicalInput.encoded
  obtain ⟨v,hv,_⟩ := hp s
  apply MarkerSearch.prepared (xs := s.encode) (t := v+u)
  rw [old s hv,he]
  rfl

def continueWith (s : Input) (xs : Bits) (hx : xs = s.encode) : Option (Bits × ℕ) :=
  match h : core s xs with
  | none => none
  | some (e,t) => do
    let (a,u) ← MarkerSearch.resume e (legal s xs hx h)
    let (ys,w) := WireWriter.witness a
    return (ys,t+u+w)

theorem same (s : Input) {u : ℕ} (hc : CanonicalInput.decode s.encode = some (s,u)) :
    MarkerSearch.run s.encode = (continueWith s s.encode rfl).map
      (fun z ↦ (z.1,u+z.2)) := by
  rw [continueWith]
  split
  · rename_i h
    have h0 := old s hc
    rw [h,Option.map_none] at h0
    rw [MarkerSearch.run]
    split
    · rfl
    · rename_i he
      rw [h0] at he
      contradiction
  · rename_i e t h
    have he : SwapDescent.run s.encode = some (⟨s.n,e⟩,u+t) := by rw [old s hc,h]; rfl
    rw [MarkerSearch.run]
    split
    · rename_i h0
      rw [he] at h0
      contradiction
    · rename_i n r w h0
      rw [he] at h0
      cases h0
      cases MarkerSearch.resume e (legal s _ rfl h) <;> simp [Nat.add_assoc]

def run (k : ℕ) (xs : Bits) (h : MarkerHeader.Encoded k xs) : Option (Bits × ℕ) :=
  let z := DirectHeader.systemInput k xs h
  (continueWith z.1 xs (by
    obtain ⟨s,rfl,hs⟩ := h
    simp only [z,DirectHeader.decoded s k hs])).map (fun a ↦ (a.1,z.2+a.2))

theorem balance (s : Input) (hs : s.n ≤ k) {u t : ℕ} {y : Bits}
    (hc : CanonicalInput.decode s.encode = some (s,u))
    (he : MarkerSearch.run s.encode = some (y,t)) :
    ∃ v, run k s.encode ⟨s,rfl,hs⟩ = some (y,v) ∧ v+u=t+MarkerHeader.cost s := by
  rw [same s hc] at he
  cases hd : continueWith s s.encode rfl with
  | none => rw [hd] at he; contradiction
  | some z =>
    obtain ⟨ys,w⟩ := z
    rw [hd] at he
    cases he
    refine ⟨MarkerHeader.cost s+w,?_,by omega⟩
    simp only [run,DirectHeader.decoded s k hs,hd,Option.map_some]

theorem emitted (s : Input) (hx : s.encode = s.encode) {y : Bits} {t : ℕ}
    (he : continueWith s s.encode hx = some (y,t)) : y.length < t := by
  rw [continueWith] at he
  split at he
  · contradiction
  · rename_i e j h
    obtain ⟨⟨a,u⟩,_,eq⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨w,hw,hl,_⟩ := QueueWitness.written a
    simp only [WireWriter.witness_eq,hw,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    omega

theorem strict (s : Input) (hs : s.n ≤ k) {y : Bits} {t : ℕ}
    (he : run k s.encode ⟨s,rfl,hs⟩ = some (y,t)) : y.length < t := by
  simp only [run,DirectHeader.decoded s k hs] at he
  cases hc : continueWith s s.encode rfl with
  | none => rw [hc] at he; contradiction
  | some z =>
    obtain ⟨a,w⟩ := z
    rw [hc] at he
    cases he
    exact (emitted s rfl hc).trans_le (Nat.le_add_left _ _)

theorem certified (k : ℕ) :
    ∃ f : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ a t, run k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ = some (TapeReplay.encode a,t) ∧
      TapeEnd.valid A b a ∧ (TapeReplay.encode a).length < t ∧
      t + (TapeReplay.encode a).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := MarkerSearch.certified k
  refine ⟨p + (15*(5*X+C (2*k.size+2))),?_⟩
  intro m A b
  let s : Input := ⟨m,k,A,b⟩
  obtain ⟨a,t,ht,hv,_,hb⟩ := hp A b
  obtain ⟨_,hq⟩ := CanonicalInput.encoded
  obtain ⟨u,hu,_⟩ := hq s
  obtain ⟨v,he,hd⟩ := balance s (k := k) le_rfl hu ht
  refine ⟨a,v,he,hv,strict s (k := k) le_rfl he,?_⟩
  have hs : MarkerHeader.cost s ≤ 15*(5*rational_linear_system_encoding_size A b+2*k.size+2) :=
    (MarkerLimit.input s).trans (Nat.mul_le_mul_left _ (size_bounds A b).2)
  simp only [eval_add,eval_mul,eval_X,eval_C,eval_ofNat]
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

end FlatnessBits.MarkerEntry
