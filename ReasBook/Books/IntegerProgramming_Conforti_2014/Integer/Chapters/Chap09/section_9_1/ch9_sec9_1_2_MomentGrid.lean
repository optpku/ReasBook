/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentBatch
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalGrid

/-! Level search for a passing batch on precisely the textbook domain.
The measured cost of a scan depends on the serialized batch length.
There is no polynomial bound here on the generation or number of trials. -/
namespace FlatnessBits.MomentBatch
open Filter Binary BitRoutine Columns AxisCost Polynomial RationalGrid
attribute [local irreducible] scan MomentCode.routine
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def trials (m n k : ℕ) : List (Candidate m n) :=
  let vs := vectors (scalars k) n
  let mats := (vectors vs n).map Matrix.of
  mats ×ˢ (mats ×ˢ (vs ×ˢ vectors (scalars k) m))

theorem cardinality (m n k : ℕ) :
    (trials m n k).length = ((2*k+1)*k) ^ (n*n + (n*n + (n+m))) := by
  simp only [trials,List.length_product,List.length_map,vectors_length,scalars_length,
    pow_add,pow_mul]

theorem present (p : Candidate m n) : ∀ᶠ k in atTop, p ∈ trials m n k := by
  have mats (M : Shape n) :
      ∀ᶠ k in atTop, M ∈ (vectors (vectors (scalars k) n) n).map Matrix.of := by
    have h : ∀ᶠ k in atTop, ∀ i j, M i j ∈ scalars k :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => scalar_mem (M i j)
    filter_upwards [h] with k hk
    exact List.mem_map.mpr ⟨Matrix.of.symm M,(vectors_mem _ _).mpr
      (fun i => (vectors_mem _ _).mpr (hk i)),Matrix.of.apply_symm_apply _⟩
  have vs {d : ℕ} (a : Fin d → ℚ) : ∀ᶠ k in atTop, a ∈ vectors (scalars k) d :=
    (eventually_all.mpr (fun i => scalar_mem (a i))).mono fun _ h => (vectors_mem _ _).mpr h
  filter_upwards [mats p.1,mats p.2.1,vs p.2.2.1,vs p.2.2.2] with k hm hd ha hw
  exact List.mem_product.mpr ⟨hm,List.mem_product.mpr ⟨hd,List.mem_product.mpr ⟨ha,hw⟩⟩⟩

def hit (k : ℕ) := (trials m n k).any (good A b)

theorem domain : (∃ k, hit A b k = true) ↔
    (interior (rational_matrix_polyhedron A b)).Nonempty ∧
    IsCompact (rational_matrix_polyhedron A b) := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨p,_,hp⟩ := List.any_eq_true.mp h
    obtain ⟨C,a,hd,hi,ho,_⟩ := valid_output A b hp
    exact (ExactRounding.domain A b).mp ⟨C,a,(ExactRounding.check_iff _ _ _ _).mpr ⟨hd,hi,ho⟩⟩
  · rintro ⟨hi,hc⟩
    obtain ⟨M,D,a,w,h⟩ := Moment.complete A b hi hc
    obtain ⟨k,hk⟩ := (present (m := m) (n := n) (M,D,a,w)).exists
    exact ⟨k,List.any_eq_true.mpr ⟨(M,D,a,w),hk,h⟩⟩

theorem success (xs : List (Candidate m n)) (h : xs.any (good A b) = true) :
    FrameRounding.Valid A b (output A b xs) := by
  obtain ⟨p,hp,hg⟩ := List.any_eq_true.mp h
  have hm := List.mem_filter.mpr ⟨hp,hg⟩
  unfold output
  cases e : xs.filter (good A b) with
  | nil => rw [e] at hm; contradiction
  | cons q qs =>
    have hq : q ∈ xs.filter (good A b) := by rw [e]; simp
    exact valid_output A b (List.mem_filter.mp hq).2

def level (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :=
  Nat.find ((domain A b).mpr ⟨hi,hc⟩)

theorem execution : ∃ p : Polynomial ℕ, ∀ {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℚ)
    (b : Fin r → ℚ) (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)),
    let k := level A b hi hc
    let xs := trials r d k
    (∀ j < k, hit A b j = false) ∧ FrameRounding.Valid A b (output A b xs) ∧
    ∃ t, Trace scan (input A b xs) (output A b xs) t ∧ t ≤ p.eval (input A b xs).length := by
  obtain ⟨p,hp⟩ := scan.polynomial
  refine ⟨p,?_⟩
  intro r d A b hi hc k xs
  have h := (domain A b).mpr ⟨hi,hc⟩
  obtain ⟨t,ht,hb⟩ := exact_steps (scanned A b xs)
  rw [← hp] at hb
  exact ⟨fun _ hj => Bool.eq_false_iff.mpr (Nat.find_min h hj),
    success A b xs (Nat.find_spec h),t,ht,hb⟩

end FlatnessBits.MomentBatch
