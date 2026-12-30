/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackDescent
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WireTraffic

/-! Exercise 9.10. Use the new descent on the original input and hand
the actual residual to the live queue. The old computation appears only
in the proof. Every instruction after the handoff has the same charge. -/
namespace FlatnessBits.StackSearch
open TapeEnd Polynomial
variable {m k : ℕ} {e : DescentResult.Result k} {xs : Bits} {d v : ℕ}

theorem origin (h : StackDescent.run xs = some (⟨k, e⟩, v)) :
    ∃ d, DescentInput.run xs = some (⟨k, e⟩, d) ∧ d ≤ v ∧ v ≤ 3 * d := by
  cases ho : DescentInput.run xs with
  | none =>
    rw [(StackDescent.malformed xs).mpr ((DescentInput.malformed xs).mp ho)] at h
    contradiction
  | some p =>
    obtain ⟨r, t⟩ := p
    obtain ⟨u, hu, lo, hi⟩ := StackDescent.same xs ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hu.symm.trans h))
    exact ⟨t, rfl, lo, hi⟩

theorem ready (h : StackDescent.run xs = some (⟨k, e⟩, v)) : LiveSearch.Good e := by
  obtain ⟨_, hd, _⟩ := origin h
  exact LiveSearch.initial hd

def run (input : Bits) : Option (Bits × ℕ) :=
  match h : StackDescent.run input with
  | none => none
  | some (⟨_, r⟩, t) => do
    let (a, u) ← LiveSearch.resume r (ready h)
    let (ys, w) := WireWriter.witness a
    return (ys, t + u + w)

theorem transfer (hd : DescentInput.run xs = some (⟨k, e⟩, d))
    (hv : StackDescent.run xs = some (⟨k, e⟩, v)) (lo : d ≤ v) :
    run xs = (LiveSearch.run xs).map (fun r ↦ (r.1, r.2 + (v - d))) := by
  rw [run, LiveSearch.accounting, hd]
  split
  · rename_i h
    rw [hv] at h
    contradiction
  · rename_i n a t h
    cases hv.symm.trans h
    simp only [LiveSearch.debit, WireWriter.witness_eq, Option.bind_eq_bind, Option.bind_some]
    cases StreamSearch.resume k e with
    | none => rfl
    | some z =>
      obtain ⟨a, u⟩ := z
      simp only [Option.bind_some, Option.pure_def, Option.map_some]
      congr 2
      omega

theorem outputs (xs : Bits) : (run xs).map Prod.fst = (LiveSearch.run xs).map Prod.fst := by
  cases hd : DescentInput.run xs with
  | none =>
    have h := (StackDescent.malformed xs).mpr ((DescentInput.malformed xs).mp hd)
    rw [run, LiveSearch.accounting, hd]
    split
    · rfl
    · rename_i he
      rw [h] at he
      contradiction
  | some p =>
    obtain ⟨⟨k, r⟩, t⟩ := p
    obtain ⟨s, hs, lo, _⟩ := StackDescent.same xs hd
    rw [transfer hd hs lo]
    cases LiveSearch.run xs <;> rfl

theorem malformed (xs : Bits) : run xs = none ↔ SystemReader.decode xs = none := by
  rw [← LiveSearch.malformed, ← Option.map_eq_none_iff (f := Prod.fst) (x := run xs),
    outputs, Option.map_eq_none_iff]

theorem output (xs ys : Bits) :
    (∃ t, run xs = some (ys, t)) ↔ (∃ t, LiveSearch.run xs = some (ys, t)) := by
  have conv (x : Option (Bits × ℕ)) :
      (∃ t, x = some (ys, t)) ↔ x.map Prod.fst = some ys := by
    rcases x with _ | ⟨z, t⟩ <;> simp
  rw [conv, conv, outputs]

variable (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)

theorem negative_iff :
    (∃ t, run (system A b) = some ([true], t)) ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b) :=
  (output _ _).trans (LiveSearch.negative_iff A b)

theorem witness (hf : contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃! z : Fin k → ℤ, Int.cast ∘ z ∈ rational_matrix_polyhedron A b ∧
      ∃ t, run (system A b) = some (false :: vector z, t) := by
  simp only [output]
  exact LiveSearch.witness A b hf

open WireTraffic

theorem textbook (k : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ e d a u i l, StackDescent.run (system A b) = some (⟨k, e⟩, d) ∧
      History e a u i l ∧ l.length ≤ i + 1 ∧ i ≤ FrontierWeight.weight k ∧
      TapeEnd.valid A b a ∧
      run (system A b) = some (TapeReplay.encode a, d + u + (WireWriter.witness a).2) ∧
      6 * volume l + 17 * l.length + LiveSearch.charge e ≤ u ∧
      d + u + (WireWriter.witness a).2 + (TapeReplay.encode a).length ≤
        p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := WireTraffic.textbook k
  refine ⟨3 * p, ?_⟩
  intro m A b
  obtain ⟨e, d, a, u, i, l, hd, hl, hn, hi, ha, hr, hc, hb⟩ := hp A b
  obtain ⟨s, hs, lo, ub⟩ := StackDescent.same _ hd
  refine ⟨e, s, a, u, i, l, hs, hl, hn, hi, ha, ?_, hc, ?_⟩
  · rw [transfer hd hs lo, hr, Option.map_some]
    congr 2
    omega
  · rw [eval_mul, eval_ofNat]
    omega

end FlatnessBits.StackSearch
