/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelWitness

namespace FlatnessBits.LevelAnswer
open Binary BranchSearch Polynomial
open DescentControl (Eligible)
open ProjectionPolynomial (size)
variable {m n : ℕ}

open LevelResults (Exact)
open PortProject (packets)

def Correct (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ) (ys : Bits) :=
  (∃ z : IntegralPointCertificate (rational_matrix_polyhedron A b), ys = false :: vector z.val) ∨
  (¬ contains_integral_point (rational_matrix_polyhedron A b) ∧ ys = [true])

theorem extracted (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ)
    (rs : BranchTape.Queue 1) (hr : Exact A b rs) :
    ∃ y, LevelWitness.machine.Emits (packets rs) y ∧ Correct A b y := by
  obtain ⟨h,_,hu,_⟩ := hr
  cases rs with
  | nil =>
    refine ⟨_,LevelWitness.empty,.inr ⟨?_,rfl⟩⟩
    rw [contains_integral_point_iff]
    rintro ⟨z,hz⟩
    have hm : z ∈ points A b := hz
    rw [← hu] at hm
    simpa [FrontierFinish.region] using hm
  | cons r rs =>
    obtain ⟨hr,hn⟩ := h r List.mem_cons_self
    have he := Nat.eq_zero_of_le_zero hn
    have hm : r.path.apply 0 ∈ points A b := by
      rw [← hu]
      exact Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr
        ⟨List.mem_cons_self,LevelWitness.member r hr he⟩⟩
    exact ⟨_,LevelWitness.firstPoint r rs he,.inl ⟨⟨_,hm⟩,rfl⟩⟩

def finish := (DescentJobs.runner DescentExit.leaf).seq LevelWitness.machine
def solve := LevelResults.process 0 finish

theorem solved : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    ∃ y t, solve (DirectionBits.input A b d) = some (y,t) ∧ Correct A b y ∧
      t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := LevelResults.charged 0 finish
  refine ⟨p,?_⟩
  intro m A b hc d hd
  obtain ⟨rs,hr,he⟩ := LevelResults.result DescentExit.leaf_ok A b hc d hd
  obtain ⟨y,hy,hc'⟩ := extracted A b rs hr
  obtain ⟨t,ht,_,bt⟩ := hp A b hc d hd y (BitRoutine.chain he hy)
  exact ⟨y,t,ht,hc',bt⟩

def search := LayerWireRoute.route solve [true]

theorem searched : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    interior (rational_matrix_polyhedron A b) = ∅ →
    ∃ y t, search (system A b) = some (y,t) ∧ Correct A b y ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨q,hq⟩ := solved
  obtain ⟨p,hp⟩ := LayerWireLimit.certified 0 solve [true] q
  refine ⟨p,?_⟩
  intro m A b hc hi
  apply hp A b (Correct A b) hc hi
  · intro e
    exact .inr ⟨by rw [contains_integral_point_iff]; simp [e],rfl⟩
  · exact fun i h => hq A b hc _ (.inl ⟨i,h,rfl⟩)

end FlatnessBits.LevelAnswer
