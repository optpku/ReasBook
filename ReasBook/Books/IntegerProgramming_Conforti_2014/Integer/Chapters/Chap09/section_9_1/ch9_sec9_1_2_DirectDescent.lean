/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectHeader
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SwapDescent

namespace FlatnessBits.DirectDescent
open LiftPath BranchSearch FixedDescent SystemReader
variable {m n : ℕ}

def Refines {α : Type} (old new : Option (α × ℕ)) : Prop :=
  ∀ {a t}, old = some (a,t) → ∃ v, new = some (a,v) ∧ v ≤ 16*t

theorem refl {α : Type} (x : Option (α × ℕ)) : Refines x x :=
  fun {_ t} h ↦ ⟨t,h,by omega⟩

theorem feed {α β : Type} {x : Option α} {f g : α → Option (β × ℕ)}
    (h : ∀ a, Refines (f a) (g a)) : Refines (x >>= f) (x >>= g) := by
  cases x with
  | none => exact refl none
  | some a => exact h a

theorem carry {α : Type} (t : ℕ) {x y : Option (α × ℕ)} (h : Refines x y) :
    Refines (do let (a,u) ← x;return (a,t+u))
            (do let (a,u) ← y;return (a,t+u)) := by
  intro b k hb
  obtain ⟨⟨a,u⟩,ha,he⟩ := Option.bind_eq_some_iff.mp hb
  obtain ⟨v,hv,hi⟩ := h ha
  cases he
  exact ⟨t+v,by rw [hv];rfl,by omega⟩

def Sim (f g : Runner m n) := ∀ A b xs, Refines (f A b xs) (g A b xs)

def emitted (s : Input) := (EmitSystem.run s).get (by
  obtain ⟨t,ht,_⟩ := EmitSystem.linear s
  rw [ht];rfl)

theorem emits (s : Input) {t : ℕ} (h : EmitSystem.run s = some (s.encode,t)) :
    emitted s = (s.encode,t) := Option.get_of_eq_some _ h

theorem legal (s : Input) : MarkerHeader.Encoded s.n (emitted s).1 := by
  obtain ⟨t,ht,_⟩ := EmitSystem.linear s
  rw [emits s ht]
  exact ⟨s,rfl,le_rfl⟩

def call (g : Runner m n) (xs : Bits) (h : MarkerHeader.Encoded n xs) : Option (Answer n × ℕ) := do
  let v := DirectHeader.systemInput n xs h
  let (M,r) ← ChildTape.check m n v.1
  let (a,u) ← g M r xs
  return (a,v.2+u)

theorem handoff (g : Runner m n) (M : Matrix (Fin m) (Fin n) ℚ) (r : Fin m → ℚ)
    (h : MarkerHeader.Encoded n (system M r)) :
    call g (system M r) h = (do
      let (a,u) ← g M r (system M r)
      return (a,MarkerHeader.cost ⟨m,n,M,r⟩+u)) := by
  have he : DirectHeader.systemInput n (system M r) h =
      (⟨m,n,M,r⟩,MarkerHeader.cost ⟨m,n,M,r⟩) := DirectHeader.decoded ⟨m,n,M,r⟩ n le_rfl
  rw [call,he]
  simp [ChildTape.check]

def lower (child : Runner m n) (A : Matrix (Fin m) (Fin (n+1)) ℚ)
    (b : Fin m → ℚ) (i : Fin m) (xs : Bits) : Option (Answer (n+1) × ℕ) := do
  let ((d,l,layer),t) ← MeasuredSelection.run n (A i) xs
  match layer with
  | none => return (none,t)
  | some j =>
    let ((c,z),e) ← RowTransform.translation d l j
    let ((M,r),w) ← ChildArithmetic.fromOrigin c A b z
    let s : Input := ⟨m,n,M,r⟩
    let v := emitted s
    let (a,u) ← call child v.1 (legal s)
    return (push c.D z a,t+e+w+v.2+u)

theorem lower_spec {f g : Runner m n} (ih : Sim f g)
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (i : Fin m) (xs : Bits) :
    Refines (descend f A b i xs) (lower g A b i xs) := by
  unfold descend lower
  apply feed
  rintro ⟨⟨d,l,_ | j⟩,t⟩
  · exact refl _
  apply feed
  rintro ⟨⟨c,z⟩,e⟩
  apply feed
  rintro ⟨⟨M,r⟩,w⟩
  let s : Input := ⟨m,n,M,r⟩
  obtain ⟨u,hu,_⟩ := EmitSystem.linear s
  have he : emitted ⟨m,n,M,r⟩ = (system M r,u) := emits s hu
  have hl := ChildTape.emitted M r hu
  have hm : MarkerHeader.cost s ≤ 15*(system M r).length := MarkerLimit.input s
  obtain ⟨q,hq,_⟩ := ChildTape.measured M r
  change EmitSystem.run ⟨m,n,M,r⟩ = some (system M r,u) at hu
  intro a k hk
  simp only [hu,Option.bind_eq_bind,Option.bind_some,ChildTape.call,hq] at hk
  cases hy : f M r (system M r) with
  | none => rw [hy] at hk; contradiction
  | some y =>
    obtain ⟨z',v⟩ := y
    rw [hy] at hk
    cases hk
    obtain ⟨l',hg,hb⟩ := ih M r _ hy
    refine ⟨t+e+w+u+(MarkerHeader.cost s+l'),?_,?_⟩
    · simp only [he,handoff,hg,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
      rfl
    · dsimp only
      omega

def after (child : Runner m n) (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (xs : Bits) (k : WordCases.Case m) (t : ℕ) : Option (Answer (n+1) × ℕ) := do
  match k with
  | .fixed i =>
    let (a,u) ← lower child A b i xs
    return (a,t+u)
  | _ => SwapDescent.after child A b xs k t

theorem after_spec {f g : Runner m n} (ih : Sim f g)
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (xs : Bits)
    (k : WordCases.Case m) (t : ℕ) :
    Refines (SwapDescent.after f A b xs k t) (after g A b xs k t) := by
  cases k with
  | empty | full | unbounded => exact refl _
  | fixed i => exact carry t (lower_spec ih A b i xs)

def compact {m : ℕ} : {n : ℕ} → Runner m n
  | 0 => CompactDescent.leaf
  | _+1 => fun A b xs ↦ do
    let (k,t) ← RowClassification.inspect A b xs
    after compact A b xs k t

theorem compact_spec (n : ℕ) : Sim (m := m) (n := n) SwapDescent.compact compact := by
  induction n with
  | zero => intro A b xs; exact refl _
  | succ n ih =>
    intro A b xs
    rw [SwapDescent.compact,compact]
    apply feed
    rintro ⟨k,t⟩
    exact after_spec ih A b xs k t

end FlatnessBits.DirectDescent
