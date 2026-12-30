/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordDomain
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CachedLoop
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetSearchCost

/-! The first stage with one domain test. The outer option signals malformed
bits. A rejected domain retains its receipt and returns no candidate. -/
namespace FlatnessBits.WordSearch
open FlatnessGeometry RationalGrid
open Columns (Shape)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def gate : Bool × ℕ := (WordDomain.check A b).get (by rw [WordDomain.execution]; rfl)

theorem gate_spec : gate A b = (DomainTest.check A b,WordDomain.cost A b) :=
  Option.get_of_eq_some _ (WordDomain.execution A b)

def run : Option (Data n × ℕ) × ℕ :=
  if h : (gate A b).1 then
    let hd := (DomainTest.check_iff A b).mp (by simpa only [gate_spec] using h)
    let z := CachedLoop.loop A b hd.1 hd.2 0 (Nat.zero_le _)
    (some z.1,(gate A b).2 + z.2)
  else (none,(gate A b).2)

def withCost {α : Type} (t : ℕ) : Option (α × ℕ) → Option α × ℕ
  | none => (none,t)
  | some (v,u) => (some v,t+u)

theorem agrees : run A b = withCost (WordDomain.cost A b) (DetSearch.run A b) := by
  by_cases h : DomainTest.check A b
  · have hg : (gate A b).1 = true := by rw [gate_spec]; exact h
    rw [run,dif_pos hg,CachedLoop.loop_eq,DetSearch.run,dif_pos h]
    simp only [withCost,gate_spec]
  · have hg : ¬ (gate A b).1 = true := by rw [gate_spec]; exact h
    rw [run,dif_neg hg,DetSearch.run,dif_neg h,withCost,gate_spec]

def first (xs : Bits) : Option (Option (Bits × ℕ) × ℕ) := do
  let s ← SystemReader.decode xs
  let (ans,t) := run s.A s.b
  return (ans.map (fun p ↦ (system (innerMatrix p.1.1) p.1.2,p.2)),t)

theorem first_spec :
    first (system A b) = some (withCost (WordDomain.cost A b) (DetSearch.first (system A b))) := by
  have e : SystemReader.decode (system A b) = some ⟨m,n,A,b⟩ :=
    SystemReader.decode_encode ⟨m,n,A,b⟩
  rw [DetSearchCost.first_system]
  cases h : DetSearch.run A b <;> simp [first,e,agrees,h,withCost]

theorem first_eq (xs : Bits) :
    (first xs).bind Prod.fst = RoundingBits.first xs := by
  rw [← DetSearch.first_eq]
  cases h : SystemReader.decode xs with
  | none => simp [first,h,DetSearch.first]
  | some s =>
    cases hr : DetSearch.run s.A s.b <;> simp [first,h,DetSearch.first,agrees,hr,withCost]

theorem rejected : (∃ t, first (system A b) = some (none,t)) ↔
    ¬ ((interior (rational_matrix_polyhedron A b)).Nonempty ∧
      IsCompact (rational_matrix_polyhedron A b)) := by
  rw [first_spec,← DetSearchCost.domain]
  cases DetSearch.first (system A b) <;> simp [withCost]

theorem success {y : Bits} {c t : ℕ} (h : first (system A b) = some (some (y, c), t)) :
    ∃ u, DetSearch.first (system A b) = some ((y,c),u) ∧ t = WordDomain.cost A b + u := by
  rw [first_spec] at h
  cases he : DetSearch.first (system A b) with
  | none => simp [he,withCost] at h
  | some z =>
    obtain ⟨p,u⟩ := z
    rw [he,withCost,Option.some.injEq,Prod.mk.injEq,Option.some.injEq] at h
    exact ⟨u,by rw [h.1],h.2.symm⟩

theorem trace {y : Bits} {c t : ℕ} (h : first (system A b) = some (some (y, c), t)) :
    ∃ (C : Shape n) (a : Fin n → ℚ), IsUnit C.det ∧
      E (innerMatrix C) a ⊆ rational_matrix_polyhedron A b ∧
      rational_matrix_polyhedron A b ⊆ E C a ∧
      y = system (innerMatrix C) a ∧ RoundingBits.first (system A b) = some (y,c) := by
  obtain ⟨_,he,_⟩ := success A b h
  exact DetSearchCost.trace A b he

theorem receipt_bound (d : ℕ) : ∃ p q : Polynomial ℕ, ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ) (y : Bits) (c t : ℕ),
    first (system U v) = some (some (y, c), t) →
      t ≤ p.eval (system U v).length + c * q.eval ((system U v).length + c.size) := by
  obtain ⟨p,hp⟩ := WordDomain.polynomial d
  obtain ⟨q,hq⟩ := DetSearchCost.receipt_bound d
  refine ⟨p,q,?_⟩
  intro r U v y c t ht
  obtain ⟨u,he,rfl⟩ := success U v ht
  exact Nat.add_le_add (hp U v) (hq U v y c u he)

end FlatnessBits.WordSearch
