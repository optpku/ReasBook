/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectDescent

namespace FlatnessBits.DirectBox
open LiftPath BranchSearch BoxReduction SystemReader
variable {m n : ℕ}

def Encoded (n : ℕ) (xs : Bits) : Prop :=
  ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ), xs = system A b

def boxedInput (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : Input :=
  ⟨m+(n+n),n,matrix A,boundedRhs A b⟩

theorem halts {xs : Bits} (h : Encoded n xs) :
    TotalRun.Halts (BoxProgram.routine n).code xs := by
  obtain ⟨m,A,b,rfl⟩ := h
  obtain ⟨t,ht⟩ := BoxProgram.emits A b
  exact ⟨_,_,_,ht⟩

def emit (n : ℕ) (xs : Bits) (h : Encoded n xs) :=
  TotalRun.run (BoxProgram.routine n).code xs (halts h)

theorem emitted (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    ∃ t, IndexedCode.compute (BoxProgram.routine n) (system A b) =
        some ((boxedInput A b).encode,t) ∧
      (∀ h : Encoded n (system A b), emit n (system A b) h = ((boxedInput A b).encode,t)) ∧
      (boxedInput A b).encode.length < t := by
  obtain ⟨t,ht,hl,_⟩ := IndexedCode.measured (BoxProgram.emits A b)
  refine ⟨t,ht,?_,hl⟩
  rw [IndexedCode.compute,IndexedCode.exact_run] at ht
  exact fun h ↦ TotalRun.agrees (halts h) ht

theorem legal {xs : Bits} (h : Encoded n xs) :
    MarkerHeader.Encoded n (emit n xs h).1 := by
  obtain ⟨m,A,b,rfl⟩ := h
  obtain ⟨t,_,he,_⟩ := emitted A b
  rw [he]
  exact ⟨boxedInput A b,rfl,le_rfl⟩

def child (n : ℕ) (xs : Bits) (hx : MarkerHeader.Encoded n xs) :
    Option (Answer n × ℕ) := do
  let (s,t) := DirectHeader.systemInput n xs hx
  if h : s.n = n then
    let (a,u) ← SwapDescent.compact s.A s.b xs
    return (h ▸ a,t+u)
  else none

def boxed (n : ℕ) (xs : Bits) (h : Encoded n xs) (prior : ℕ) :
    Option (Answer n × ℕ) := do
  let v := emit n xs h
  let (a,u) ← child n v.1 (legal h)
  return (a,prior+v.2+u)

theorem child_balance (s : Input) {a : Answer s.n} {u t : ℕ}
    (hc : CanonicalInput.decode s.encode = some (s,u))
    (h : SwapDescent.child s.n s.encode = some (a,t)) :
    ∃ v, child s.n s.encode ⟨s,rfl,le_rfl⟩ = some (a,v) ∧ v+u=t+MarkerHeader.cost s := by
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
    exact ⟨MarkerHeader.cost s+j,rfl,by omega⟩

theorem balance (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {a : Answer n} {t prior u : ℕ}
    (hc : CanonicalInput.decode (boxedInput A b).encode = some (boxedInput A b,u))
    (h : SwapDescent.boxed n (system A b) prior = some (a,t)) :
    ∃ v, boxed n (system A b) ⟨m,A,b,rfl⟩ prior = some (a,v) ∧
      v+u=t+MarkerHeader.cost (boxedInput A b) ∧ v ≤ 16*t := by
  obtain ⟨w,hw,he,hl⟩ := emitted A b
  simp only [SwapDescent.boxed,hw,Option.bind_eq_bind,Option.bind_some] at h
  obtain ⟨⟨y,j⟩,hy,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  obtain ⟨v,hv,hb⟩ := child_balance (boxedInput A b) hc hy
  have hs := MarkerLimit.input (boxedInput A b)
  refine ⟨prior+w+v,?_,by omega,by omega⟩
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
    else SwapDescent.after SwapDescent.compact A b xs c t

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
      obtain ⟨v,hv,_,hvb⟩ := balance A b hu h
      exact ⟨v,hv,hvb⟩
    · rw [if_neg e] at h ⊢
      exact ⟨_,h,by omega⟩

end FlatnessBits.DirectBox
