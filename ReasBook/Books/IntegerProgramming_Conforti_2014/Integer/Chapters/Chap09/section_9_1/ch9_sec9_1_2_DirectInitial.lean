/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectBox

namespace FlatnessBits.DirectInitial
open LiftPath BranchSearch SystemReader
open DirectBox (Encoded emit emitted legal boxedInput)
variable {m n : ℕ}

def child (n : ℕ) (xs : Bits) (hx : MarkerHeader.Encoded n xs) :
    Option (Answer n × ℕ) := do
  let (s,t) := DirectHeader.systemInput n xs hx
  if h : s.n = n then
    let (a,u) ← DirectDescent.compact s.A s.b xs
    return (h ▸ a,t+u)
  else none

def boxed (n : ℕ) (xs : Bits) (h : Encoded n xs) (prior : ℕ) :
    Option (Answer n × ℕ) := do
  let v := emit n xs h
  let (a,u) ← child n v.1 (legal h)
  return (a,prior+v.2+u)

theorem child_bound (s : Input) {a : Answer s.n} {u t : ℕ}
    (hc : CanonicalInput.decode s.encode = some (s,u))
    (h : SwapDescent.child s.n s.encode = some (a,t)) :
    ∃ v, child s.n s.encode ⟨s,rfl,le_rfl⟩ = some (a,v) ∧ v ≤ 16*t+MarkerHeader.cost s := by
  simp only [SwapDescent.child,hc,Option.bind_eq_bind,Option.bind_some] at h
  rw [child,DirectHeader.system_eq,MarkerHeader.decoded s s.n le_rfl]
  dsimp only
  rw [dif_pos rfl]
  cases e : SwapDescent.compact s.A s.b s.encode with
  | none => rw [e] at h; contradiction
  | some z =>
    obtain ⟨b,j⟩ := z
    rw [e] at h
    cases h
    obtain ⟨w,hw,hb⟩ := DirectDescent.compact_spec s.n s.A s.b s.encode e
    exact ⟨MarkerHeader.cost s+w,by rw [hw]; rfl,by omega⟩

theorem boxed_bound (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {a : Answer n} {t prior u : ℕ}
    (hc : CanonicalInput.decode (boxedInput A b).encode = some (boxedInput A b,u))
    (h : SwapDescent.boxed n (system A b) prior = some (a,t)) :
    ∃ v, boxed n (system A b) ⟨m,A,b,rfl⟩ prior = some (a,v) ∧
      v ≤ 16*t := by
  obtain ⟨w,hw,he,hl⟩ := emitted A b
  simp only [SwapDescent.boxed,hw,Option.bind_eq_bind,Option.bind_some] at h
  obtain ⟨⟨y,j⟩,hy,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  obtain ⟨v,hv,hb⟩ := child_bound (boxedInput A b) hc hy
  have hs := MarkerLimit.input (boxedInput A b)
  refine ⟨prior+w+v,?_,by omega⟩
  simp only [boxed,he]
  change child n (boxedInput A b).encode ⟨boxedInput A b,rfl,le_rfl⟩ = some (y,v) at hv
  rw [hv]
  rfl

def initial {m : ℕ} : {n : ℕ} → (A : Matrix (Fin m) (Fin n) ℚ) → (b : Fin m → ℚ) →
    (xs : Bits) → xs = system A b → Option (Answer n × ℕ)
  | 0,A,b,xs,_ => CompactDescent.leaf A b xs
  | n+1,A,b,xs,h => do
    let (c,t) ← RowClassification.inspect A b xs
    if c = .unbounded then boxed (n+1) xs ⟨m,A,b,h⟩ t
    else DirectDescent.after DirectDescent.compact A b xs c t

theorem transfer (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {a : Answer n} {t : ℕ} (h : SwapDescent.initial A b (system A b) = some (a,t)) :
    ∃ v, initial A b (system A b) rfl = some (a,v) ∧ v ≤ 16*t := by
  cases n with
  | zero => exact ⟨t,h,by omega⟩
  | succ n =>
    rw [SwapDescent.initial] at h
    rw [initial]
    obtain ⟨⟨c,w⟩,he,h⟩ := Option.bind_eq_some_iff.mp h
    rw [he]
    simp only [Option.bind_eq_bind,Option.bind_some] at *
    by_cases e : c = .unbounded
    · rw [if_pos e] at h ⊢
      obtain ⟨_,hp⟩ := CanonicalInput.encoded
      obtain ⟨u,hu,_⟩ := hp (boxedInput A b)
      obtain ⟨v,hv,hvb⟩ := boxed_bound A b hu h
      exact ⟨v,hv,hvb⟩
    · rw [if_neg e] at h ⊢
      exact DirectDescent.after_spec (DirectDescent.compact_spec n) A b (system A b) c w h

end FlatnessBits.DirectInitial
