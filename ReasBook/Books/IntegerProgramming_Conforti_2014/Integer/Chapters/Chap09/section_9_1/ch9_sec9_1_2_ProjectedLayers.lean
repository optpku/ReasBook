/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerBatch
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerPartition

/-! The branching step for a supplied flat direction in Exercise 9.10.
No extrema are supplied. Project first, then use the actual endpoints
to build the children. The subtotal does not cover host enumeration
of the levels, record assembly or recursive search in the children. -/
namespace FlatnessBits.ProjectedLayers
open BranchSearch Polynomial
open LayerBatch (Record expected record mass)
open ProjectionPolynomial (size)
variable {m n : ℕ}

abbrev Result (n : ℕ) := Option (Cut n × List (Record n))

def payload : Result n → ℕ
  | none => 0
  | some (c, ys) => RestoreSize.matrixSize c.T + mass ys

variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def run (d : Fin (n + 1) → ℤ) (xs : Bits) : Option (Result n × ℕ) := do
  let (a, t) ← DirectionExtrema.run n (Binary.frame (vector d) ++ xs)
  match a with
  | none => return (none, t)
  | some (l, u) =>
    let (out, v) ← LayerBatch.run A b d l u
    return (some out, t + v)

def Sound : Result n → Prop
  | none => rational_matrix_polyhedron A b = ∅
  | some (c, ys) =>
    c.Valid A b ∧
    ys = expected c A b c.levels ∧
    (∀ y ∈ ys, SystemReader.decode y.2.2 =
        some ⟨m, n, c.childA A, c.childb A b y.1⟩ ∧
      y.2.1 = c.origin y.1 ∧
      IsCompact (rational_matrix_polyhedron (c.childA A) (c.childb A b y.1))) ∧
    (⋃ y ∈ ys, restore c.D y.2.1 '' points (c.childA A) (c.childb A b y.1)) = points A b

theorem exact (hc : IsCompact (rational_matrix_polyhedron A b)) {d : Fin (n + 1) → ℤ}
    (hd : d ≠ 0) {l u : ℚ} (he : Projection.extrema A b d = some (l, u)) :
    let c := makeCut d l u
    Sound A b (some (c, expected c A b c.levels)) := by
  intro c
  have hv : c.Valid A b := ⟨hd, (NormalForm.transform_spec d).1,
    (NormalForm.transform_spec d).2, Projection.encloses A b d hc he⟩
  refine ⟨hv, rfl, ?_, ?_⟩
  · intro y hy
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact ⟨SystemReader.decode_encode ⟨m, n, c.childA A, c.childb A b j⟩, rfl,
      reduced_compact A b c.T (c.origin j) hv.2.1 hc⟩
  · ext z
    simp only [Set.mem_iUnion, expected, List.mem_map]
    constructor
    · rintro ⟨y, ⟨j, _, rfl⟩, x, hx, rfl⟩
      exact LayerPartition.restore_mem c A b j x hx
    · intro hz
      have h := (LayerPartition.exact c A b hv).symm ▸ hz
      simp only [Set.mem_iUnion] at h
      obtain ⟨j, hj, hj'⟩ := h
      exact ⟨record c A b j, ⟨j, hj, rfl⟩, hj'⟩

noncomputable def envelope (n : ℕ) : Polynomial ℕ :=
  X + (4 * (C (4 ^ (n + 1)) * (X + 4)) + 1)

theorem length (d : Fin (n + 1) → ℤ) {l u : ℚ}
    (he : Projection.extrema A b d = some (l, u)) :
    LayerBatch.size A b d l u ≤ (envelope n).eval (size A b d) := by
  simp only [LayerBatch.size, envelope, eval_add, eval_mul, eval_C, eval_X, eval_ofNat,
    eval_one, size]
  exact Nat.add_le_add_left (Projection.extrema_size _ _ _ he) _

noncomputable def cap (n : ℕ) := ⌈flat_direction_bound (n + 1) + 1⌉₊

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron U v) →
    ∀ d : FlatDirectionCertificate (rational_matrix_polyhedron U v),
    ∃ r t, run U v d.1 (system U v) = some (r, t) ∧ Sound U v r ∧
      t + payload r ≤ p.eval (size U v d.1) := by
  obtain ⟨p, hp⟩ := DirectionExtrema.certified n
  obtain ⟨q, hq⟩ := LayerBatch.certified n
  refine ⟨p + C (cap n + 1) * q.comp (envelope n), ?_⟩
  intro a U v hc d
  obtain ⟨t, ht, bt⟩ := hp U v d.1
  unfold DirectionBits.input at ht
  rw [eval_add, eval_mul, eval_C, eval_comp]
  cases he : Projection.extrema U v d.1 with
  | none =>
    have hs := Projection.extrema_spec U v d.1 hc
    rw [he] at ht hs
    refine ⟨none, t, ?_, hs, (Nat.add_zero t).le.trans (bt.trans (Nat.le_add_right _ _))⟩
    rw [run]
    exact feed ht rfl
  | some pair =>
    obtain ⟨l, u⟩ := pair
    rw [he] at ht
    let c := makeCut d.1 l u
    obtain ⟨w, hw, bw⟩ := hq U v d.1 l u
    have hn : c.levels.length ≤ cap n := by
      have hb := (Projection.branch_count U v hc d he).trans (Nat.le_ceil _)
      exact_mod_cast hb
    refine ⟨some (c, expected c U v c.levels), t + w, ?_, exact U v hc d.2.1 he, ?_⟩
    · rw [run]
      refine feed ht ?_
      exact feed hw rfl
    · rw [payload, Nat.add_assoc t, ← Nat.add_assoc w]
      exact Nat.add_le_add bt (bw.trans (Nat.mul_le_mul (Nat.add_le_add_right hn 1)
        (evalMono _ (length U v d.1 he))))

end FlatnessBits.ProjectedLayers
