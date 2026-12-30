/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap10.section_10_3.ch10_sec10_3_3_theorem_10_10
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap10.section_10_4.ch10_sec10_4_1_proposition_10_12

open Function

-- Semantic recall note: no deferred Lean semantic-search tool such as `lean_leansearch` was
-- available in this environment, so this file uses the canonical mathlib iterate notation
-- `(N^[t]) P` for the textbook closure `N^t`.

namespace Monotone

/-- A `1`-indexed sequence whose successor terms are bounded by a monotone endomap is bounded by
the corresponding iterates of that endomap. -/
theorem seq_le_iterate_of_succ
    {α : Type*} [Preorder α] {f : α → α} (hf : Monotone f)
    {x : α} {s : ℕ → α}
    (h1 : s 1 ≤ f x)
    (hs : ∀ n : ℕ, 1 ≤ n → s (n + 1) ≤ f (s n))
    {n : ℕ}
    (hn : 1 ≤ n) :
    s n ≤ (f^[n]) x := by
  rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
  let x' : ℕ → α := fun m ↦ s (m + 1)
  let y' : ℕ → α := fun m ↦ (f^[m]) (f x)
  have h0 : x' 0 ≤ y' 0 := by
    simpa [x', y'] using h1
  have hx : ∀ m < k, x' (m + 1) ≤ f (x' m) := by
    intro m hm
    simpa [x', Nat.add_assoc] using hs (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
  have hy : ∀ m < k, f (y' m) ≤ y' (m + 1) := by
    intro m hm
    simp [y', Function.iterate_succ_apply']
  simpa [x', y', Function.iterate_succ_apply, Nat.add_comm] using hf.seq_le_seq k h0 hx hy

end Monotone

section Theorem1011

variable {α : Type*}

/-- Theorem 10.11. For any ambient type `α`, let `P : Set α`, let `N` be a monotone one-step
operator on subsets of `α`, and let `S t` denote a `1`-indexed relaxation sequence. If
`S 1 ⊆ N P` and each successive level satisfies `S (t + 1) ⊆ N (S t)`, then every positive level
is contained in the corresponding iterate `N^t = (N^[t]) P`. The textbook Sherali-Adams statement
for `P ⊆ ℝ^n` is the specialization `α := Fin n → ℝ`. -/
theorem sherali_adams_relaxation_subset_n_iterate
    (P : Set α)
    (N : Set α → Set α)
    (S : ℕ → Set α)
    (hN_mono : Monotone N)
    (hS_one : S 1 ⊆ N P)
    (hS_step : ∀ t : ℕ, 1 ≤ t → S (t + 1) ⊆ N (S t))
    {t : ℕ}
    (ht : 1 ≤ t) :
    S t ⊆ (N^[t]) P :=
  hN_mono.seq_le_iterate_of_succ hS_one hS_step ht

end Theorem1011

namespace SheraliAdams
open scoped SheraliAdamsNotation Matrix
noncomputable section
variable {n t : ℕ} {P : System n} {y : Moment n}

def point (y : Moment n) (j : Fin n) := y {j}

def branch (y : Moment n) (j : Fin n) (side : Bool) : Moment n :=
  fun S => if side then y (insert j S) else y S - y (insert j S)

def normalized (z : Moment n) : Moment n := fun S => (z ∅)⁻¹ * z S

theorem mass_insert (y : Moment n) (I J : Finset (Fin n)) (j : Fin n) (hj : j ∉ J) :
    mass y I (insert j J) = mass y I J - mass y (insert j I) J := by
  unfold mass
  rw [Finset.sum_powerset_insert hj,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun K hK => ?_
  have hk : j ∉ K := fun h => hj (Finset.mem_powerset.mp hK h)
  rw [Finset.card_insert_of_notMem hk,pow_succ,Finset.union_insert,Finset.insert_union]
  ring

theorem mass_shared (y : Moment n) (I J : Finset (Fin n)) (j : Fin n)
    (hi : j ∈ I) (hj : j ∈ J) : mass y I J = 0 := by
  have h := mass_insert y I (J.erase j) j (by simp)
  simpa [Finset.insert_erase hj,Finset.insert_eq_of_mem hi] using h

theorem mass_branch (y : Moment n) (I J : Finset (Fin n)) (j : Fin n) (s : Bool) :
    mass (branch y j s) I J =
      if s then mass y (insert j I) J else mass y I (insert j J) := by
  cases s
  · have h : mass (branch y j false) I J = mass y I J - mass y (insert j I) J := by
      simp [mass,branch,mul_sub,Finset.sum_sub_distrib,Finset.insert_union]
    rw [h]
    by_cases hj : j ∈ J
    · simp [Finset.insert_eq_of_mem hj,mass_shared y (insert j I) J j (by simp) hj]
    · exact (mass_insert y I J j hj).symm
  · simp [mass,branch,Finset.insert_union]

theorem mass_normalized (y : Moment n) (I J : Finset (Fin n)) :
    mass (normalized y) I J = (y ∅)⁻¹ * mass y I J := by
  simp only [mass,normalized,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Also covers repeated literals and contradictory literals after conditioning. -/
theorem extended_rows (hy : y ∈ R_{t}(P)) (I J : Finset (Fin n))
    (hc : I.card + J.card ≤ t) :
    P.rows (mass y I J) (fun k => mass y (insert k I) J) := by
  by_cases hd : Disjoint I J
  · by_cases hl : 1 ≤ I.card + J.card
    · exact hy.2.2 I J hd hl hc
    have hi : I = ∅ := Finset.card_eq_zero.mp (by omega)
    have hj : J = ∅ := Finset.card_eq_zero.mp (by omega)
    simpa [hi,hj] using hy.2.1
  obtain ⟨j,hi,hj⟩ := Finset.not_disjoint_iff.mp hd
  have he (k : Fin n) : mass y (insert k I) J = 0 :=
    mass_shared y _ _ j (Finset.mem_insert_of_mem hi) hj
  simp [System.rows,mass_shared y I J j hi hj,he]

theorem branch_rows (hy : y ∈ R_{t+1}(P)) (j : Fin n) (s : Bool)
    (I J : Finset (Fin n)) (hc : I.card + J.card ≤ t) :
    P.rows (mass (branch y j s) I J) (fun k => mass (branch y j s) (insert k I) J) := by
  cases s
  · simp only [mass_branch,Bool.false_eq_true,↓reduceIte]
    exact extended_rows hy _ _ (by have := Finset.card_insert_le j J; omega)
  · simp only [mass_branch,↓reduceIte]
    simpa only [Finset.insert_comm j] using extended_rows hy (insert j I) J
      (by have := Finset.card_insert_le j I; omega)

theorem branch_base (hy : y ∈ R_{t+1}(P)) (j : Fin n) (s : Bool) :
    P.rows (branch y j s ∅) (point (branch y j s)) := by
  simpa [point] using branch_rows hy j s ∅ ∅ (by simp)

/-- Claim 1, derived directly from (10.9). -/
theorem condition_mem (hy : y ∈ R_{t+1}(P)) (j : Fin n) (s : Bool)
    (hp : 0 < branch y j s ∅) : normalized (branch y j s) ∈ R_{t}(P) := by
  let z := branch y j s
  have hr (I J : Finset (Fin n)) (hc : I.card + J.card ≤ t) :
      P.rows (mass (normalized z) I J) (fun k => mass (normalized z) (insert k I) J) := by
    simp only [mass_normalized]
    have h := branch_rows hy j s I J hc
    have hn : 0 ≤ (z ∅)⁻¹ := inv_nonneg.mpr hp.le
    constructor
    · intro k
      exact ⟨mul_nonneg hn (h.1 k).1,mul_le_mul_of_nonneg_left (h.1 k).2 hn⟩
    · intro r
      rw [mul_left_comm (P.b r)]
      simp_rw [mul_left_comm (P.A r _) ((z ∅)⁻¹),← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h.2 r) hn
  refine ⟨inv_mul_cancel₀ hp.ne',?_,fun I J _ _ h => hr I J h⟩
  simpa [z] using hr ∅ ∅ (by simp)


theorem lower_level (hy : y ∈ R_{t+1}(P)) : y ∈ R_{t}(P) :=
  ⟨hy.1,hy.2.1,fun I J hd hl hu => hy.2.2 I J hd hl (by omega)⟩

def index (i : Fin (n+1)) : Finset (Fin n) := Fin.cases ∅ (fun j => {j}) i

def witness (y : Moment n) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => y (index i ∪ index j)

theorem first_col (hy : y ∈ R_{t}(P)) :
    witness y *ᵥ lifted_basis 0 = homogenized_point (point y) := by
  rw [mulVec_lifted_basis]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [witness,index,hy.1,homogenized_point,point]

variable {K : Set (Fin n → ℝ)}

/-- Zero-mass branches have zero first moments by the two box rows.
No division at an endpoint is used. -/
theorem branch_factor (hy : y ∈ R_{t+1}(P)) (hx : point y ∈ K)
    (hbranch : ∀ j s, 0 < branch y j s ∅ → point (normalized (branch y j s)) ∈ K)
    (j : Fin n) (s : Bool) :
    0 ≤ branch y j s ∅ ∧ ∃ x ∈ K, point (branch y j s) = branch y j s ∅ • x := by
  have hb := (branch_base hy j s).1
  have h := (hb j).1.trans (hb j).2
  refine ⟨h,?_⟩
  rcases h.eq_or_lt with hz | hp
  · refine ⟨point y,hx,?_⟩
    rw [← hz,zero_smul]
    exact funext fun i => le_antisymm ((hb i).2.trans_eq hz.symm) (hb i).1
  · refine ⟨_,hbranch j s hp,?_⟩
    ext i
    simp only [point,normalized,Pi.smul_apply,smul_eq_mul]
    rw [mul_inv_cancel_left₀ hp.ne']

theorem witness_valid (hy : y ∈ R_{t+1}(P)) (hx : point y ∈ K)
    (hbranch : ∀ j s, 0 < branch y j s ∅ → point (normalized (branch y j s)) ∈ K) :
    IsLovaszSchrijverMatrix K (witness y) := by
  have hc (j : Fin n) (s : Bool) :
      Fin.cons (branch y j s ∅) (point (branch y j s)) ∈ homogenized_cone K := by
    obtain ⟨hn,x,hx',he⟩ := branch_factor hy hx hbranch j s
    refine ⟨_,hn,x,subset_convexHull ℝ K hx',?_⟩
    rw [he]
    ext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [homogenized_point]
  refine ⟨?_,?_,?_,?_⟩
  · ext i j
    exact congrArg y (Finset.union_comm _ _)
  · rw [first_col hy]
    exact homogenized_point_mem_homogenized_cone K (subset_convexHull ℝ K hx)
  · intro j
    constructor
    · convert hc j true using 1
      rw [mulVec_lifted_basis]
      ext i
      refine Fin.cases ?_ (fun k => ?_) i <;>
        simp [point,branch,witness,index,Finset.pair_comm]
    · convert hc j false using 1
      rw [Matrix.mulVec_sub,mulVec_lifted_basis,mulVec_lifted_basis]
      ext i
      refine Fin.cases ?_ (fun k => ?_) i <;>
        simp [point,branch,witness,index,Finset.pair_comm]
  · intro i
    simp [witness,index]

def level (P : System n) (t : ℕ) := point '' sherali_adams_relaxation P t

theorem level_step (P : System n) (t : ℕ) :
    level P (t+1) ⊆ lovasz_schrijver_N (level P t) := by
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨witness y,witness_valid hy ⟨_,lower_level hy,rfl⟩
    (fun j s hp => ⟨_,condition_mem hy j s hp,rfl⟩),first_col hy⟩

theorem point_mem (hy : y ∈ R_{t}(P)) : point y ∈ P.points := by
  have hr := hy.2.1
  rw [hy.1] at hr
  exact hr

/-- Theorem 10.11, derived for the concrete projection of (10.9). -/
theorem level_subset_iterate (P : System n) (t : ℕ) :
    level P t ⊆ (lovasz_schrijver_N^[t]) P.points := by
  induction t with
  | zero =>
    rintro _ ⟨y,hy,rfl⟩
    exact point_mem hy
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (level_step P t).trans (lovasz_schrijver_N_mono ih)

end
end SheraliAdams

namespace SheraliAdams
open scoped SheraliAdamsNotation
open MixedLovaszSchrijver
variable {n t : ℕ} {P : System n} {y : Moment n} {K : Set (Fin n → ℝ)}

/-- A direct bridge to the column-based operator of Theorem 10.10, without
identifying two different homogenizations on arbitrary sets. -/
theorem conditioned_columns (hy : y ∈ R_{t+1}(P)) (hx : point y ∈ K)
    (hb : ∀ j s, 0 < branch y j s ∅ → point (normalized (branch y j s)) ∈ K)
    (j : Fin n) :
    Column K (point y j) (point (branch y j true)) ∧
    Column K (1 - point y j) (point y - point (branch y j true)) := by
  have h (s : Bool) : Column K (branch y j s ∅) (point (branch y j s)) := by
    obtain ⟨hn,x,hx',he⟩ := branch_factor hy hx hb j s
    rcases hn.eq_or_lt with hz | hp
    · rw [← hz,zero_smul] at he
      exact Or.inr ⟨hz.symm,he.symm ▸ zero_mem_recessionCone⟩
    · exact Or.inl ⟨hp,x,hx',he⟩
  refine ⟨h true,?_⟩
  have h₀ := h false
  change Column K (y ∅ - y {j}) _ at h₀
  rw [hy.1] at h₀
  exact h₀

theorem level_subset_column_iterate (P : System n) (t : ℕ) :
    level P t ⊆ ((step (Nat.le_refl n))^[t]) P.points := by
  induction t with
  | zero =>
    rintro _ ⟨y,hy,rfl⟩
    exact point_mem hy
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rintro _ ⟨y,hy,rfl⟩
    have hx := ih ⟨_,lower_level hy,rfl⟩
    refine ⟨hx, fun j => point (branch y j true), ?_, fun j => ⟨?_,
      conditioned_columns hy hx (fun i s hp => ih ⟨_,condition_mem hy i s hp,rfl⟩) j⟩⟩
    · intro i j
      exact congrArg y (Finset.pair_comm i j)
    · simp [point,branch]

end SheraliAdams
