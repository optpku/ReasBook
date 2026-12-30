/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentTrace

/-! Total level traversal. The decreasing measure proves termination.
The accumulated quantity is the sum of the actual two-stack scan steps.
It excludes construction of the grids, their serialization and host control. -/
namespace FlatnessBits.MomentBatch
open Binary AxisCost Polynomial
attribute [local irreducible] scan
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def read (k : ℕ) : Bits × ℕ :=
  (readLevel A b k).get (by
    obtain ⟨y,t,h,_⟩ := level_spec A b k
    rw [h]; rfl)

theorem read_spec (k : ℕ) :
    Trace scan (words A b k) (read A b k).1 (read A b k).2 ∧
    Found A b k (read A b k).1 := by
  obtain ⟨y,t,h,ht,_,hf⟩ := level_spec A b k
  have he : read A b k = (y,t) := by
    unfold read
    apply Option.some.inj
    rw [Option.some_get,h]
  rw [he]
  exact ⟨ht,hf⟩

attribute [local irreducible] read level hit

variable (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
  (hc : IsCompact (rational_matrix_polyhedron A b))

include hi hc in
theorem advance (j : ℕ) (hj : j ≤ level A b hi hc) (he : (read A b j).1 = []) :
    j < level A b hi hc := by
  refine lt_of_le_of_ne hj ?_
  intro eq
  have hit' : hit A b (level A b hi hc) = true := by
    unfold level; exact Nat.find_spec ((domain A b).mpr ⟨hi,hc⟩)
  rcases (read_spec A b j).2 with h|h
  · exact h.2.2 he
  · have hh := h.1
    rw [eq] at hh
    exact Bool.false_ne_true (hh.symm.trans hit')

def collect (get : ℕ → Bits × ℕ) (P : ℕ → Bits → ℕ → Prop)
    (stop : ℕ) (step : ∀ j, j ≤ stop → (get j).1 = [] → j < stop)
    (more : ∀ j y u, (get j).1 = [] → P (j + 1) y u → P j y ((get j).2 + u))
    (done : ∀ j, j ≤ stop → (get j).1 ≠ [] → P j (get j).1 (get j).2)
    (j : ℕ) (hj : j ≤ stop) : {p : Bits × ℕ // P j p.1 p.2} :=
  let r := get j
  if h : r.1 = [] then
    let g := collect get P stop step more done (j + 1) (step j hj h)
    ⟨(g.val.1,r.2 + g.val.2),more j _ _ h g.property⟩
  else ⟨r,done j hj h⟩
termination_by stop - j
decreasing_by
  have := step j hj h
  omega

def runFrom (j : ℕ) (hj : j ≤ level A b hi hc) :
    {p : Bits × ℕ // History A b j (level A b hi hc) p.1 p.2 ∧
      FrameRounding.Valid A b p.1} := by
  refine collect (read A b)
    (fun i y u => History A b i (level A b hi hc) y u ∧ FrameRounding.Valid A b y)
    (level A b hi hc) (advance A b hi hc) ?_ ?_ j hj
  · intro i y u he hv
    have ht := (read_spec A b i).1
    rw [he] at ht
    exact ⟨History.next ht hv.1,hv.2⟩
  · intro i hle hne
    rcases (read_spec A b i).2 with ⟨hy,hv,_⟩|⟨_,he⟩
    · have e : i = level A b hi hc :=
        le_antisymm hle (by unfold level; exact Nat.find_min' ((domain A b).mpr ⟨hi,hc⟩) hy)
      refine ⟨?_,hv⟩
      rw [← e]
      exact History.last (read_spec A b i).1 hne
    · exact (hne he).elim

def solve (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :=
  (runFrom A b hi hc 0 (Nat.zero_le _)).val

theorem correct : History A b 0 (level A b hi hc) (solve A b hi hc).1 (solve A b hi hc).2 ∧
    FrameRounding.Valid A b (solve A b hi hc).1 :=
  (runFrom A b hi hc 0 (Nat.zero_le _)).property

end FlatnessBits.MomentBatch
