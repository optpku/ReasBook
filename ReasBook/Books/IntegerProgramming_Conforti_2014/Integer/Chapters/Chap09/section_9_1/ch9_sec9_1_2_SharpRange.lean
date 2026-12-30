/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrintedBasisCode

namespace FlatnessBits.SharpRange
open Binary BitRoutine Polynomial Columns FromReduction FlatnessGeometry
attribute [local irreducible] DimensionRead.choose SharpProgram.routine

def machine (p : Polynomial ℕ) : ℕ → BitRoutine
  | 0 => SharpProgram.routine 0 p
  | d+1 => DimensionRead.choose (d+1) (SharpProgram.routine (d+1) p) (machine p d)

theorem dispatch {n : ℕ} (M : Shape n) (b : Fin n → ℚ) {p : Polynomial ℕ} {y : Bits}
    (he : (SharpProgram.routine n p).Emits (system M b) y)
    (d : ℕ) (hn : n ≤ d) : (machine p d).Emits (system M b) y := by
  induction d with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hn
    exact he
  | succ d ih =>
    rw [machine]
    apply DimensionRead.chosen
    split
    · subst n
      exact he
    · exact ih (by omega)

theorem bounded_cost (d : ℕ) (r : BitRoutine) :
    ∃ q : Polynomial ℕ, ∀ {m n : ℕ}, n ≤ d →
      ∀ (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (y : Bits),
      r.Emits (system A b) y → ∃ t, IndexedCode.compute r (system A b) = some (y,t) ∧
        y.length < t ∧ t ≤ q.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := r.polynomial
  refine ⟨p.comp (5*X+C (2*d+2)),?_⟩
  intro m n hn A b y h
  obtain ⟨t,ht,hl,hb⟩ := IndexedCode.measured h
  refine ⟨t,ht,hl,hb.trans ?_⟩
  rw [← hp,eval_comp,eval_add,eval_mul,eval_ofNat,eval_X,eval_C]
  apply evalMono
  have := (size_bounds A b).2
  have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

theorem measured (d : ℕ) : ∃ p q : Polynomial ℕ, ∀ n ≤ d,
    ∀ (M : Shape n) (b : Fin n → ℚ), IsUnit M.det →
    ∃ (c : Cert (E M b)) (t : ℕ),
      IndexedCode.compute (machine p d) (system M b) = some (encodeSharp c,t) ∧
      (encodeSharp c).length < t ∧ t ≤ q.eval (rational_linear_system_encoding_size M b) := by
  obtain ⟨p,hp⟩ := PrintedFuel.exists_size
  obtain ⟨q,hq⟩ := bounded_cost d (machine p d)
  refine ⟨p,q,?_⟩
  intro n hn M b hm
  obtain ⟨c,he⟩ := SharpProgram.emitted hp M b hm
  exact ⟨c,hq hn M b _ (dispatch M b he d hn)⟩

theorem correct (d : ℕ) : ∃ s : Solver, ∀ n ≤ d, EllipsoidCorrect s n := by
  obtain ⟨p,hp⟩ := PrintedFuel.exists_size
  obtain ⟨q,hq⟩ := (machine p d).polynomial
  refine ⟨⟨(machine p d).code,q⟩,?_⟩
  intro n hn M b hm
  obtain ⟨c,he⟩ := SharpProgram.emitted hp M b hm
  exact ⟨c,to_solver q hq (dispatch M b he d hn)⟩

theorem pipeline (d : ℕ) : ∃ (s : Pipeline) (p : Polynomial ℕ), ∀ n ≤ d,
    RoundingCorrect s.first n ∧ EllipsoidCorrect s.second n ∧ PolytopeCorrect s n ∧
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      (interior (rational_matrix_polyhedron A b)).Nonempty →
      IsCompact (rational_matrix_polyhedron A b) →
      ∃ (c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
          (FlatDirectionCertificate (rational_matrix_polyhedron A b))) (t : ℕ),
        s.runPair (system A b) (s.bound.eval (system A b).length) = some (encodeCertificate c,t) ∧
          (encodeCertificate c).length < t ∧
          t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨r,hr⟩ := RoundingRange.correct d
  obtain ⟨q,hq⟩ := correct d
  obtain ⟨p,hp⟩ := (Pipeline.mk r q).uniform_textbook_cost
  refine ⟨⟨r,q⟩,p,?_⟩
  intro n hn
  have hh : PolytopeCorrect ⟨r,q⟩ n := polytope_of_rounding_and_ellipsoid (hr n hn) (hq n hn)
  refine ⟨hr n hn,hq n hn,hh,?_⟩
  intro m A b hi hc
  obtain ⟨c,h⟩ := hh A b hi hc
  exact ⟨c,hp A b hc _ h⟩

end FlatnessBits.SharpRange
