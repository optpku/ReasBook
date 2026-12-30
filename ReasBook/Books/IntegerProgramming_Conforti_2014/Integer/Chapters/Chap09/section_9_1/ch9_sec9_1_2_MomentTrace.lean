/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentGrid

/-! A level consumes the actual bit program result. Failed levels emit
the empty string, disjoint from every encoded system. -/
namespace FlatnessBits.MomentBatch
open Binary AxisCost Polynomial
attribute [local irreducible] scan
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def words (k : ℕ) := input A b (trials m n k)
def readLevel (k : ℕ) := IndexedCode.compute scan (words A b k)
def Found (k : ℕ) (y : Bits) :=
  (hit A b k = true ∧ FrameRounding.Valid A b y ∧ y ≠ []) ∨
  (hit A b k = false ∧ y = [])

theorem level_spec (k : ℕ) :
    ∃ y t, readLevel A b k = some (y,t) ∧ Trace scan (words A b k) y t ∧
    t ≤ scan.fuel (words A b k).length ∧ Found A b k y := by
  obtain ⟨t,ht,hb⟩ := exact_steps (scanned A b (trials m n k))
  refine ⟨_,t,ht.1,ht,hb,?_⟩
  cases h : hit A b k with
  | true =>
    have hv := success A b (trials m n k) h
    refine Or.inl ⟨h,hv,?_⟩
    obtain ⟨C,a,_,_,_,he,_⟩ := hv
    rw [he]
    intro e
    have := congrArg List.length e
    rw [system_length,List.length_nil] at this
    omega
  | false =>
    refine Or.inr ⟨h,?_⟩
    have he : (trials m n k).filter (good A b) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      have hh : hit A b k = true := List.any_eq_true.mpr ⟨x,List.mem_filter.mp hx⟩
      rw [h] at hh
      contradiction
    simp [output,he]

/-- A contiguous sequence ending at the first nonempty answer.
Each summand is an interpreter stopping time, verified at every fuel. -/
inductive History : ℕ → ℕ → Bits → ℕ → Prop
  | last {k y t} (run : Trace scan (words A b k) y t) (hy : y ≠ []) :
      History k k y t
  | next {j k y t u} (run : Trace scan (words A b j) [] t)
      (rest : History (j+1) k y u) : History j k y (t+u)

theorem unique {j k l t u : ℕ} {x y : Bits} (h : History A b j k x t)
    (g : History A b j l y u) : k = l ∧ x = y ∧ t = u := by
  induction h generalizing l u y with
  | last r hx =>
    cases g with
    | last s _ =>
      exact ⟨rfl,Prod.mk.inj (Option.some.inj (r.1.symm.trans s.1))⟩
    | next s _ => exact (hx (Prod.mk.inj (Option.some.inj (r.1.symm.trans s.1))).1).elim
  | next r _ ih =>
    cases g with
    | last s hy => exact (hy (Prod.mk.inj (Option.some.inj (s.1.symm.trans r.1))).1).elim
    | next s rest =>
      obtain ⟨e,f,g⟩ := ih rest
      exact ⟨e,f,congrArg₂ Nat.add (Prod.mk.inj (Option.some.inj (r.1.symm.trans s.1))).2 g⟩

end FlatnessBits.MomentBatch
