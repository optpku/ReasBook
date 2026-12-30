/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UniformBits
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoutedRows

/-! The full-dimensionality decision needs just the absence of
marked rows. Test the mask on the bit machine without converting a unary
answer into a host index. The index-producing scan is retained for branching. -/
namespace FlatnessBits.UniformRows
open Polynomial RowWalk
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def check (xs : Bits) : Option (Bool × ℕ) := do
  if n = 0 then return (true,0)
  let (ys,t) ← RowCursor.start xs
  let (flags,u) ← collect (RoutedFixed.test A b) m ys
  let (ok,v) ← UniformBits.check false flags
  return (ok,t+u+v)

private theorem none_iff (f : Fin m → Bool) :
    decide (∀ i, f i = false) = ((List.finRange m).find? f).isNone := by
  apply Bool.eq_iff_iff.mpr
  simp [List.find?_eq_none]

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron U v) →
    (rational_matrix_polyhedron U v).Nonempty → ∃ t,
    check U v (system U v) = some (DomainTest.noFixed U v,t) ∧
      t ≤ p.eval (system U v).length := by
  cases n with
  | zero => exact ⟨0,fun _ _ _ _ ↦ ⟨0,rfl,Nat.zero_le _⟩⟩
  | succ n =>
    obtain ⟨p,hp⟩ := RoutedFixed.certified (n+1)
    refine ⟨envelope p+1,?_⟩
    intro m U v hc hne
    let xs := system U v
    have hm : m ≤ xs.length := (RowComparison.rows_le U v).trans (size_bounds U v).1
    obtain ⟨t,ht,ha⟩ := RowCursor.start_spec xs
    obtain ⟨u,hu,hb⟩ := collect_spec (RoutedFixed.test U v) xs (p.eval xs.length)
      0 (WordRows.flag U v) (by omega) (by simpa using hp U v)
    obtain ⟨w,hw,hd⟩ := UniformBits.certified false (WordRows.flag U v)
    have hrows := (WordRows.execution U v).symm.trans (WordRows.scan_spec U v hc hne)
    rw [none_iff,(Prod.mk.inj (Option.some.inj hrows)).1] at hw
    refine ⟨t+u+w,?_,?_⟩
    · change check U v xs = _
      simp only [check,Nat.succ_ne_zero,if_false,ht,hu,hw,Option.bind_eq_bind,Option.bind_some,
        Option.pure_def,DomainTest.noFixed]
    · rw [eval_add,eval_one]
      have hl := dominates m xs.length p hm
      unfold limit at hl
      change t+u+w ≤ (envelope p).eval xs.length+1
      omega

end FlatnessBits.UniformRows
