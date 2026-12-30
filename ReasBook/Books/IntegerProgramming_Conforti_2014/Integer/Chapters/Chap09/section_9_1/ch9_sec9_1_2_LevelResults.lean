/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelJobs

namespace FlatnessBits.LevelResults
open Binary BranchSearch Polynomial
open DescentControl (Eligible)
open ProjectionPolynomial (size)
variable {m n : ℕ}

open DescentJobs (jobs runner)
open PortProject (packets)
open FrontierFinish (region)

def process (n : ℕ) (f : BitRoutine) (xs : Bits) :=
  LevelJobs.chain (LevelJobs.prepare n xs) (IndexedCode.compute f)

theorem charged (n : ℕ) (f : BitRoutine) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    ∀ y, f.Emits (jobs A b d) y →
    ∃ t, process n f (DirectionBits.input A b d) = some (y,t) ∧
      y.length < t ∧ t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := LevelJobs.prepared n
  obtain ⟨q,hq⟩ := f.polynomial
  refine ⟨p + q.comp p,?_⟩
  intro m A b hc d hd y hy
  obtain ⟨t,ht,_,lt,bt⟩ := hp A b hc d hd
  obtain ⟨u,hu,lu,bu⟩ := IndexedCode.measured hy
  rw [← hq] at bu
  rw [eval_add,eval_comp]
  exact ⟨_,LevelJobs.combined ht hu,lu.trans_le (Nat.le_add_left _ _),
    Nat.add_le_add bt (bu.trans (evalMono _ (lt.le.trans bt)))⟩

def Exact (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (rs : BranchTape.Queue (n+1)) :=
  LayerImages.ready rs ∧ LayerSlices.distinct rs ∧ region rs = points A b ∧
    ∀ r ∈ rs, Function.Injective r.path.apply

theorem result {f : BitRoutine} (hf : DescentExit.Implements n f)
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    (d : Fin (n+1) → ℤ) (hd : Eligible A b d) :
    ∃ rs, Exact A b rs ∧ (runner f).Emits (jobs A b d) (packets rs) := by
  have hn : d ≠ 0 := by
    rcases hd with ⟨i,hi,rfl⟩ | ⟨z,rfl⟩
    · exact (scan_spec A b hi).1
    · exact z.2.1
  obtain ⟨rs,w,he,hr,hs,hu,_⟩ := LayerSlices.partition A b hc d hn
  have hb := LayerBill.complete A b d hc hn he
  exact ⟨rs,⟨hr,hs,hu,LayerBill.injective A b d hb⟩,DescentProjection.projected hf A b d hb⟩

def partition := process 0 (runner DescentExit.leaf)
def decision := process 0 ((runner DescentExit.leaf).seq PortBatch.test)

theorem partitioned : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    ∃ rs t, Exact A b rs ∧ partition (DirectionBits.input A b d) = some (packets rs,t) ∧
      (packets rs).length < t ∧ t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := charged 0 (runner DescentExit.leaf)
  refine ⟨p,?_⟩
  intro m A b hc d hd
  obtain ⟨rs,hv,he⟩ := result DescentExit.leaf_ok A b hc d hd
  obtain ⟨t,ht,bt⟩ := hp A b hc d hd _ he
  exact ⟨rs,t,hv,ht,bt⟩

theorem decided : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    ∃ ok t, decision (DirectionBits.input A b d) = some ([ok],t) ∧
      (ok = true ↔ contains_integral_point (rational_matrix_polyhedron A b)) ∧
      t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := charged 0 ((runner DescentExit.leaf).seq PortBatch.test)
  refine ⟨p,?_⟩
  intro m A b hc d hd
  obtain ⟨rs,⟨hr,_,hu,_⟩,he⟩ := result DescentExit.leaf_ok A b hc d hd
  obtain ⟨ok,ht,ho⟩ := DescentDecision.indicator rs hr
  obtain ⟨t,h,_,bt⟩ := hp A b hc d hd _ (BitRoutine.chain he ht)
  rw [hu] at ho
  exact ⟨ok,t,h,by rw [contains_integral_point_iff]; exact ho,bt⟩

end FlatnessBits.LevelResults
