/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_8_2.ch4_sec4_8_2_theorem_4_36
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_12.IntegerVerifier

/-! Theorem 4.36. The decision predicate uses real continuous coordinates.
Both blocks of a proposed certificate are arbitrary normalized rationals.
Only the first block is tested for integrality. -/
namespace MILP436
open ChapterOneCheck EncodingSize Matrix

structure Input where
  m : ℕ
  n : ℕ
  p : ℕ
  A : Matrix (Fin m) (Fin n) ℚ
  G : Matrix (Fin m) (Fin p) ℚ
  b : Fin m → ℚ

def feasible (s : Input) := (nonnegative_rational_mixed_integer_points s.A s.G s.b).Nonempty

def bits (s : Input) :=
  s.m.size + s.n.size + s.p.size + 3 +
    rationalMatrix s.A + rationalMatrix s.G + rationalVector s.b

structure Table (s : Input) where
  x : Fin s.n → ℚ
  y : Fin s.p → ℚ

def length {s : Input} (w : Table s) := rationalVector w.x + rationalVector w.y

def point {s : Input} (w : Table s) : MixedRealPoint s.n s.p := (LP.rv w.x,LP.rv w.y)

/-- The sign scan includes the entire signed numerator field. -/
def sign (q : ℚ) : Test := (decide (0 ≤ q.num),q.num.natAbs.size + 1)

def discrete (q : ℚ) : Test :=
  let a := sign q
  let b := LP.IntegerSystem.whole q
  (a.1 && b.1,a.2+b.2+1)

def line (s : Input) (w : Table s) (i : Fin s.m) : Test :=
  leRow (Fin.append (s.A i) (s.G i)) (Fin.append w.x w.y) (s.b i)

/-- A sequential scan of input and witness for each requested row and
each variable block. Each field can be located and copied with counters
padded to the combined length. -/
def transfer (l : ℕ) := (l+1)*(4*l+6)

def check (s : Input) (w : Table s) : Test :=
  let a := every fun j => discrete (w.x j)
  let b := every fun j => sign (w.y j)
  let c := every (line s w)
  (a.1 && b.1 && c.1,a.2+b.2+c.2+(s.m+2)*transfer (bits s + length w)+2)

lemma sign_spec (q : ℚ) : (sign q).1 = true ↔ 0 ≤ (q : ℝ) := by
  simp only [sign,decide_eq_true_eq,Rat.num_nonneg,Rat.cast_nonneg]

lemma discrete_spec (q : ℚ) :
    (discrete q).1 = true ↔ 0 ≤ (q : ℝ) ∧ (q : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := by
  simp only [discrete,Bool.and_eq_true,sign_spec,LP.IntegerSystem.whole,decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h
    refine ⟨q.num,?_⟩
    rw [← Rat.cast_intCast,(Rat.den_eq_one_iff q).mp h]
  · rintro ⟨z,hz⟩
    have h : (z : ℚ) = q := Rat.cast_injective (α := ℝ) (by simpa using hz)
    rw [← h,Rat.den_intCast]

lemma line_spec (s : Input) (w : Table s) (i : Fin s.m) :
    (line s w i).1 = true ↔
      (LP.rm s.A *ᵥ LP.rv w.x + LP.rm s.G *ᵥ LP.rv w.y) i ≤ (s.b i : ℝ) := by
  rw [line,leRow_spec,Fin.sum_univ_add,← Rat.cast_le (K := ℝ)]
  simp [LP.rm,LP.rv,Matrix.mulVec,dotProduct]

/-- Exact membership for every table, without a bound or a promise
of integrality, nonnegativity or feasibility. -/
theorem check_iff (s : Input) (w : Table s) :
    (check s w).1 = true ↔ point w ∈ nonnegative_rational_mixed_integer_points s.A s.G s.b := by
  simp only [check,Bool.and_eq_true,every_spec,discrete_spec,sign_spec,line_spec,forall_and]
  rw [nonnegative_rational_mixed_integer_points,mem_mixed_integer_points_iff,
    mem_mixed_integer_lattice_iff,mem_integerVectors_iff_forall]
  change (((0 ≤ LP.rv w.x ∧ _) ∧ 0 ≤ LP.rv w.y) ∧
    LP.rm s.A *ᵥ LP.rv w.x + LP.rm s.G *ᵥ LP.rv w.y ≤ LP.rv s.b) ↔
    ((LP.rm s.A *ᵥ LP.rv w.x + LP.rm s.G *ᵥ LP.rv w.y ≤ LP.rv s.b ∧
      0 ≤ LP.rv w.x ∧ 0 ≤ LP.rv w.y) ∧ _)
  exact ⟨fun h => ⟨⟨h.2,h.1.1.1,h.1.2⟩,h.1.1.2⟩,
    fun h => ⟨⟨⟨h.1.2.1,h.2⟩,h.1.2.2⟩,h.1.1⟩⟩

/-- In the absence of inequalities the origin is always a witness. Its
explicit n+p fields need not be written or even traversed. -/
def compact (s : Input) : Input :=
  if s.m = 0 then ⟨0,0,0,0,0,0⟩ else s

lemma zero_rows (s : Input) (hm : s.m = 0) : feasible s := by
  refine ⟨((0 : Fin s.n → ℝ),(0 : Fin s.p → ℝ)),⟨?_,le_rfl,le_rfl⟩,?_⟩
  · apply mem_rational_mixed_polyhedron_iff.mpr
    intro i; have := i.isLt; omega
  · exact ⟨0,funext fun _ => by simp⟩

lemma compact_iff (s : Input) : feasible s ↔ feasible (compact s) := by
  unfold compact
  split
  next hm => exact iff_of_true (zero_rows s hm) (zero_rows _ rfl)
  · rfl

def verify (s : Input) (w : Table (compact s)) : Test :=
  let r := check (compact s) w
  (r.1,r.2+bits s+1)

theorem sound (s : Input) (w : Table (compact s)) (h : (verify s w).1 = true) : feasible s :=
  (compact_iff s).mpr ⟨point w,(check_iff ..).mp h⟩

end MILP436
