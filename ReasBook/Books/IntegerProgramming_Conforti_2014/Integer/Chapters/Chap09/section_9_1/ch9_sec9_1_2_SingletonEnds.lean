/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoutedDomain
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EmitSystem
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_InputEquality

/-! Equality of canonical endpoints, counting both emissions and the bit comparison. -/
namespace FlatnessBits.SingletonEnds

def check : Option (ℚ × ℚ) → Option (Bool × ℕ)
  | none => some (false, 0)
  | some (l,u) => do
    let (x,t) ← EmitSystem.entry l
    let (y,r) ← EmitSystem.entry u
    let (eq,v) ← InputEquality.check x y
    return (eq, t + r + v)

def same : Option (ℚ × ℚ) → Bool
  | none => false
  | some (l,u) => decide (l = u)

theorem encode_eq (l u : ℚ) : rational l = rational u ↔ l = u := by
  refine ⟨fun h ↦ ?_, congrArg rational⟩
  have he := SystemReader.readQ_spec l []
  rw [h, SystemReader.readQ_spec, Option.some.injEq, Prod.mk.injEq] at he
  exact he.1.symm

theorem compare_spec (l u : ℚ) :
    ∃ t, check (some (l,u)) = some (decide (l = u),t) ∧
      t ≤ 40 * (rational l).length + 30 * (rational u).length + 9 := by
  obtain ⟨t,ht,bt⟩ := EmitSystem.entry_spec l
  obtain ⟨r,hr,br⟩ := EmitSystem.entry_spec u
  obtain ⟨v,hv,bv⟩ := InputEquality.linear (rational l) (rational u)
  simp only [encode_eq] at hv
  refine ⟨t+r+v, ?_, by omega⟩
  simp [check, ht, hr, hv]

theorem certified (s : Projection.System 1) (k : ℕ) (h : Projection.Fits s k) :
    ∃ t, check (Endpoints.bounds s.A s.b) = some (same (Endpoints.bounds s.A s.b),t) ∧
      t ≤ 1000*k + 1000 := by
  cases he : Endpoints.bounds s.A s.b with
  | none => exact ⟨0, rfl, Nat.zero_le _⟩
  | some p =>
    obtain ⟨l,u⟩ := p
    have hs := Endpoints.bounds_size s.A s.b (fun i ↦ h.1 i 0) h.2 he
    obtain ⟨t,ht,bt⟩ := compare_spec l u
    rw [rational_length, rational_length] at bt
    exact ⟨t,ht,by omega⟩

end FlatnessBits.SingletonEnds
