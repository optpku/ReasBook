/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ScaledBound
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordSearch

/-! First-stage execution from the input bits. The accepted inner matrix
is passed directly to the encoder, with no further scaling operation. -/
namespace FlatnessBits.ScaledSearch
open RationalGrid RoundingSearch ScaledBound FlatnessGeometry
open WordSearch (gate gate_spec)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def run : Option (Data n × ℕ) × ℕ :=
  let g := gate A b
  if h : g.1 then
    let hd := (DomainTest.check_iff A b).mp (by simpa only [g,gate_spec] using h)
    let (v,t) := ScaledLoop.loop A b hd.1 hd.2 0 (Nat.zero_le _)
    (some v,g.2+t)
  else (none,g.2)

def first (xs : Bits) : Option (Option (Bits × ℕ) × ℕ) := do
  let s ← SystemReader.decode xs
  let (ans,t) := run s.A s.b
  return (ans.map (fun p ↦ (system p.1.1 p.1.2,p.2)),t)

theorem on_system : first (system A b) = some
    ((run A b).1.map (fun p ↦ (system p.1.1 p.1.2,p.2)),(run A b).2) := by
  have e : SystemReader.decode (system A b) = some ⟨m,n,A,b⟩ :=
    SystemReader.decode_encode ⟨m,n,A,b⟩
  simp [first,e]

theorem rejected (h : ¬ DomainTest.check A b = true) :
    run A b = (none,WordDomain.cost A b) := by
  have hg : ¬ (gate A b).1 = true := by rw [gate_spec]; exact h
  simp only [run,dif_neg hg]
  rw [gate_spec]

theorem success (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b)) :
    run A b =
      (some (ScaledInspect.scaled (generate A b hi hk),attempts A b hi hk),
        WordDomain.cost A b + total A b hi hk) := by
  have hg : (gate A b).1 = true := by
    rw [gate_spec]
    exact (DomainTest.check_iff A b).mpr ⟨hi,hk⟩
  have ht : (gate A b).2 = WordDomain.cost A b := congrArg Prod.snd (gate_spec A b)
  simp only [run,dif_pos hg,ScaledLoop.execution,ht]
  rw [ScaledLoop.count_spec A b hi hk 0 (Nat.zero_le _),total,Finset.range_eq_Ico]
  rfl

theorem agrees : (run A b).1 =
    (RoundingLoop.run A b).map (fun p ↦ (ScaledInspect.scaled p.1,p.2)) := by
  rw [RoundingLoop.run]
  split
  · rename_i he
    obtain ⟨hi,hk⟩ := (DomainTest.check_iff A b).mp he
    rw [success A b hi hk, Option.map_some,← (RoundingLoop.loop_spec A b hi hk 0 (Nat.zero_le _)).1]
    rfl
  · rename_i he
    rw [rejected A b he]
    rfl

theorem first_eq (xs : Bits) : (first xs).bind Prod.fst = RoundingBits.first xs := by
  cases hx : SystemReader.decode xs with
  | none => simp [first,hx,RoundingBits.first]
  | some s =>
    cases hr : RoundingLoop.run s.A s.b <;>
      simp [first,hx,RoundingBits.first,agrees,hr,ScaledInspect.scaled]

theorem trace {y : Bits} {c t : ℕ} (hr : first (system A b) = some (some (y, c), t)) :
    ∃ C a, RoundingLoop.run A b = some ((C,a),c) ∧ IsUnit C.det ∧
      E (innerMatrix C) a ⊆ rational_matrix_polyhedron A b ∧
      rational_matrix_polyhedron A b ⊆ E C a ∧
      y = system (innerMatrix C) a ∧
      SystemReader.decode y = some ⟨n,n,innerMatrix C,a⟩ := by
  apply RoundingBits.first_spec A b
  rw [← first_eq,hr]
  rfl

theorem certified (d : ℕ) : ∃ p q : Polynomial ℕ, ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    ∃ ans t, first (system U v) = some (ans,t) ∧
      let c := ans.elim 0 Prod.snd
      t ≤ p.eval (system U v).length + c * q.eval ((system U v).length + c.size) := by
  obtain ⟨p,hp⟩ := WordDomain.polynomial d
  obtain ⟨q,hq⟩ := ScaledBound.polynomial d
  refine ⟨p,q,?_⟩
  intro r U v
  refine ⟨_,_,on_system U v,?_⟩
  by_cases h : DomainTest.check U v = true
  · obtain ⟨hi,hk⟩ := (DomainTest.check_iff U v).mp h
    rw [success U v hi hk]
    exact Nat.add_le_add (hp U v) (hq U v hi hk)
  · rw [rejected U v h]
    exact (hp U v).trans (Nat.le_add_right _ _)

end FlatnessBits.ScaledSearch
