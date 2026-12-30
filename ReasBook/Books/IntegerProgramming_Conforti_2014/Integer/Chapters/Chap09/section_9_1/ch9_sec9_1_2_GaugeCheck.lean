/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_GaugeProduct

namespace FlatnessBits.GaugeCheck
open Binary BitRoutine RowArithmetic GaugeProduct GraphJoin
open scoped Matrix
attribute [local irreducible] difference GaugeProduct.product sum excess LineNearest.nearest
variable {n : ℕ} {s : Bits}

def address (i : Fin n) := AttachWord.routine (frame (List.replicate i.val true))
def center (i : Fin n) := (address i).seq (IntegerRows.rhs n)
def matrix (i k : Fin n) := (address i).seq (RowAccess.cell k)
def coordinate (f : Fin n → BitRoutine) (i : Fin n) :=
  sum (fun k => GaugeProduct.product (matrix i k) (difference (f k) (center k)))
def energy (f : Fin n → BitRoutine) :=
  sum (fun i => GaugeProduct.product (coordinate f i) (coordinate f i))
def reject (f : Fin n → BitRoutine) := (energy f).seq excess

variable (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ)

theorem centered (i : Fin n) : (center i).Emits (system C a) (rational (a i)) :=
  chain (AttachWord.emits _ _) (IntegerRows.right C a i)

theorem component (f : Fin n → BitRoutine) (y : Fin n → ℚ)
    (h : ∀ k, (f k).Emits (system C a) (rational (y k))) (i : Fin n) :
    (coordinate f i).Emits (system C a) (rational ((C *ᵥ (y-a)) i)) :=
  summed _ (fun k => C i k * (y k - a k)) (fun k =>
    times (chain (AttachWord.emits _ _) (RowAccess.cell_spec C a i k))
      (minus (h k) (centered C a k)))

theorem computed (f : Fin n → BitRoutine) (y : Fin n → ℚ)
    (h : ∀ k, (f k).Emits (system C a) (rational (y k))) :
    (reject f).Emits (system C a) [!(VertexTest.inside C a y)] := by
  have he : (energy f).Emits (system C a) (rational (∑ i, ((C *ᵥ (y-a)) i)^2)) := by
    apply summed
    intro i
    rw [sq]
    exact times (component C a f y h i) (component C a f y h i)
  simpa only [reject,VertexTest.inside,decide_not] using chain he (tested _)

def point (i : Fin n) := (center i).seq LineNearest.nearest
def cast (p : BitRoutine) := together p (erase.seq (AttachWord.routine (natural 1)))
def routine (n : ℕ) := reject (fun i : Fin n => cast (point i))

theorem as_rat {r : BitRoutine} {j : ℤ} (h : r.Emits s (integer j)) :
    (cast r).Emits s (rational (j : ℚ)) := by
  have he : erase.Emits s [] := ⟨1,rfl⟩
  simpa [cast,rational] using concat h (chain he (AttachWord.emits (natural 1) []))

theorem nearest : (routine n).Emits (system C a)
    [!(VertexTest.inside C a (fun i => (round (a i) : ℚ)))] :=
  computed C a _ _ (fun k => as_rat (chain (centered C a k) (LineNearest.evaluated _)))

theorem measured (n : ℕ) : ∃ p : Polynomial ℕ, ∀ (M : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ),
    ∃ w t, IndexedCode.compute (routine n) (system M v) = some ([w],t) ∧
      (w = false ↔ VertexTest.realVec (fun i => (round (v i) : ℚ)) ∈ FlatnessGeometry.E M v) ∧
      1 < t ∧ t ≤ p.eval (rational_linear_system_encoding_size M v) := by
  obtain ⟨p,hp⟩ := (routine n).textbook n
  refine ⟨p,?_⟩
  intro M v
  obtain ⟨t,ht,hl,hb⟩ := hp M v _ (nearest M v)
  refine ⟨_,t,by rw [IndexedCode.compute,IndexedCode.exact_run,ht],?_,hl,hb⟩
  rw [← VertexTest.inside_iff]
  cases VertexTest.inside M v (fun i => (round (v i) : ℚ)) <;> decide

end FlatnessBits.GaugeCheck
