/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch19.Corollary_19_56
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Discrete

/-! # Theorem 19.52 · Keune, *Number Fields* -/

@[expose] public section

universe u v

namespace NumberFieldText.Ch19

/-- Exactness of the inverse limit of pointwise exact sequences of
compact Hausdorff groups. Compatibility of the component maps makes
the resulting maps homomorphisms on the compatible threads. -/
theorem projectiveLimit_exact {I : Type u} [Preorder I] [IsDirectedOrder I]
    (A B C : I → Type v) [∀ i, Group (A i)] [∀ i, Group (B i)] [∀ i, Group (C i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)] [∀ i, TopologicalSpace (C i)]
    [∀ i, IsTopologicalGroup (A i)] [∀ i, IsTopologicalGroup (B i)]
    [∀ i, IsTopologicalGroup (C i)]
    [∀ i, T2Space (A i)] [∀ i, T2Space (B i)] [∀ i, T2Space (C i)]
    [∀ i, CompactSpace (A i)] [∀ i, CompactSpace (B i)] [∀ i, CompactSpace (C i)]
    (a : ∀ ⦃i j : I⦄, i ≤ j → A j →* A i) (b : ∀ ⦃i j : I⦄, i ≤ j → B j →* B i)
    (c : ∀ ⦃i j : I⦄, i ≤ j → C j →* C i)
    [InverseSystem (fun _ _ h => a h)] [InverseSystem (fun _ _ h => b h)]
    [InverseSystem (fun _ _ h => c h)]
    (ha : ∀ i j (h : i ≤ j), Continuous (a h))
    (hb : ∀ i j (h : i ≤ j), Continuous (b h))
    (hc : ∀ i j (h : i ≤ j), Continuous (c h))
    (f : ∀ i, A i →* B i) (g : ∀ i, B i →* C i)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (hfa : ∀ i j (h : i ≤ j), (b h).comp (f j) = (f i).comp (a h))
    (hgb : ∀ i j (h : i ≤ j), (c h).comp (g j) = (g i).comp (b h))
    (hex : ∀ i, (f i).range = (g i).ker) :
    ∀ x : ↥(projectiveLimit B (fun _ _ h => b h)),
      (∀ i, g i (x.val i) = 1) ↔
      ∃ y : ↥(projectiveLimit A (fun _ _ h => a h)), ∀ i, f i (y.val i) = x.val i := by
  classical
  intro x
  constructor
  · intro hx
    rcases isEmpty_or_nonempty I with he | he
    · let y : ↥(projectiveLimit A (fun _ _ h => a h)) :=
        ⟨fun i => 1, by intro i; exact (IsEmpty.false i).elim⟩
      exact ⟨y, fun i => isEmptyElim i⟩
    let T (k : I) : Set (∀ i, A i) :=
      {y | f k (y k) = x.1 k ∧ ∀ i (h : i ≤ k), a h (y k) = y i}
    have closedT (k : I) : IsClosed (T k) := by
      apply IsClosed.inter (isClosed_eq ((hf k).comp (continuous_apply k)) continuous_const)
      change IsClosed {y : ∀ i, A i | ∀ i (h : i ≤ k), a h (y k) = y i}
      simp only [Set.setOf_forall]
      apply isClosed_iInter
      intro i
      apply isClosed_iInter
      intro h
      exact isClosed_eq ((ha i k h).comp (continuous_apply k)) (continuous_apply i)
    have nonemptyT (k : I) : (T k).Nonempty := by
      have hk : x.1 k ∈ (f k).range := by rw [hex]; exact hx k
      obtain ⟨w, hw⟩ := hk
      let y (i : I) : A i := if h : i ≤ k then a h w else 1
      have hy (i : I) (h : i ≤ k) : y i = a h w := dif_pos h
      have hyk : y k = w := (hy k le_rfl).trans (InverseSystem.map_self (f := fun _ _ h => a h) w)
      exact ⟨y, by rw [hyk]; exact hw, fun i h => by rw [hyk, hy i h]⟩
    have anti {i j : I} (h : i ≤ j) : T j ⊆ T i := by
      intro y hy
      obtain ⟨hyf, hya⟩ := hy
      constructor
      · rw [← hya i h, ← MonoidHom.comp_apply, ← hfa, MonoidHom.comp_apply, hyf]
        exact x.2 h
      · intro l hl
        rw [← hya i h, InverseSystem.map_map (f := fun _ _ h => a h)]
        exact hya l (hl.trans h)
    have dir : Directed (· ⊇ ·) T := fun i j => by
      obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
      exact ⟨k, anti hi, anti hj⟩
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      T dir nonemptyT (fun i => (closedT i).isCompact) closedT
    have hys := Set.mem_iInter.mp hy
    exact ⟨⟨y, fun {i j} h => (hys j).2 i h⟩, fun i => (hys i).1⟩
  · rintro ⟨y, hy⟩ i
    change x.1 i ∈ (g i).ker
    rw [← hex, ← hy]
    exact ⟨_, rfl⟩

end NumberFieldText.Ch19
