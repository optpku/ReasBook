/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_4.ch7_sec7_4_theorem_7_18
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_2.ch8_sec8_2_theorem_8_2
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_2.ch8_sec8_2_example_8_12

open scoped BigOperators

-- Declarations for this item will be appended below by the statement pipeline.

section Remark813

variable {α : Type*} [Fintype α]

/-- The binary master coefficients are the `0`-`1` multipliers whose total mass is `1`. -/
def binary_master_weights (lam : α → ℝ) : Prop :=
  (∑ a, lam a) = 1 ∧ ∀ a, lam a = 0 ∨ lam a = 1

/-- `binary_master_weights lam` unfolds to the convexity equation together with the `0`-`1`
restriction on every multiplier. -/
theorem binary_master_weights_iff {lam : α → ℝ} :
    binary_master_weights lam ↔
      (∑ a, lam a) = 1 ∧ ∀ a, lam a = 0 ∨ lam a = 1 :=
  Iff.rfl

/-- Helper for Remark 8.13: the one-hot family at `a` is a binary master family. -/
lemma binary_master_weights_single [DecidableEq α] (a : α) :
    binary_master_weights (fun b ↦ if b = a then 1 else 0) := by
  constructor
  · -- Only the anchor index contributes to the total mass.
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb
      simp
    · intro ha
      exact False.elim (ha (by simp))
  · -- Every coefficient of the one-hot family is either `0` or `1`.
    intro b
    by_cases hb : b = a
    · right
      simp [hb]
    · left
      simp [hb]

/-- A family of binary master coefficients has a unique active multiplier. -/
theorem existsUnique_eq_one_of_binary_master_weights {lam : α → ℝ}
    (hbin : binary_master_weights lam) :
    ∃! a, lam a = 1 := by
  classical
  rcases hbin with ⟨hsum, h01⟩
  -- First show that some coefficient must equal `1`, otherwise the total mass is `0`.
  have hexists : ∃ a, lam a = 1 := by
    by_contra hnot
    have hallZero : ∀ a, lam a = 0 := by
      intro a
      rcases h01 a with hzero | hone
      · exact hzero
      · exfalso
        exact hnot ⟨a, hone⟩
    have hsumZero : (∑ a, lam a) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro a ha
      exact hallZero a
    linarith
  rcases hexists with ⟨a, ha⟩
  -- Splitting off the active coefficient shows every other coefficient sums to `0`.
  have hsplit :
      (Finset.univ.erase a).sum lam + lam a = 1 := by
    calc
      (Finset.univ.erase a).sum lam + lam a = ∑ b, lam b := by
        exact Finset.univ.sum_erase_add lam (Finset.mem_univ a)
      _ = 1 := hsum
  have hsumEraseZero : (Finset.univ.erase a).sum lam = 0 := by
    linarith [ha, hsplit]
  have hzeroOff :
      ∀ b ∈ Finset.univ.erase a, lam b = 0 := by
    have hnonneg : ∀ b ∈ Finset.univ.erase a, 0 ≤ lam b := by
      intro b hb
      rcases h01 b with hzero | hone <;> linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsumEraseZero
  refine ⟨a, ha, ?_⟩
  intro b hb
  by_cases hba : b = a
  · exact hba
  · exfalso
    have hbZero : lam b = 0 := hzeroOff b (by simp [hba])
    linarith

/-- Binary master weights are Dantzig-Wolfe coefficients once all ray variables vanish. -/
theorem dantzig_wolfe_coefficients_of_binary_master_weights
    {K H : ℕ} {lam : Fin K → ℝ} {mu : Fin H → ℝ}
    (hbin : binary_master_weights lam)
    (hmu : ∀ h, mu h = 0) :
    dantzig_wolfe_coefficients lam mu := by
  rcases hbin with ⟨hsum, h01⟩
  refine ⟨hsum, ?_, ?_⟩
  · intro k
    rcases h01 k with hzero | hone <;> linarith
  · intro h
    simp [hmu h]

/-- With binary master coefficients, the projected point is exactly one of the listed generators. -/
theorem sum_smul_eq_generator_of_binary_master_weights
    {β : Type*} [AddCommMonoid β] [Module ℝ β]
    (v : α → β) {lam : α → ℝ}
    (hbin : binary_master_weights lam) :
    ∃ a, (∑ b, lam b • v b) = v a := by
  classical
  rcases hbin with ⟨hsum, h01⟩
  rcases existsUnique_eq_one_of_binary_master_weights ⟨hsum, h01⟩ with ⟨a, ha, hunique⟩
  -- Any coefficient different from the active one must vanish.
  have hzeroOff : ∀ b, b ≠ a → lam b = 0 := by
    intro b hba
    rcases h01 b with hzero | hone
    · exact hzero
    · exfalso
      exact hba (hunique b hone)
  have hsumEraseZero : (Finset.univ.erase a).sum (fun b ↦ lam b • v b) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro b hb
    have hbZero : lam b = 0 := hzeroOff b (Finset.mem_erase.mp hb).1
    simp [hbZero]
  refine ⟨a, ?_⟩
  -- Splitting the sum at the active index collapses the weighted average to `v a`.
  calc
    ∑ b, lam b • v b = (Finset.univ.erase a).sum (fun b ↦ lam b • v b) + lam a • v a := by
      simpa using (Finset.univ.sum_erase_add (fun b ↦ lam b • v b) (by simp : a ∈ Finset.univ)).symm
    _ = 0 + lam a • v a := by rw [hsumEraseZero]
    _ = v a := by simp [ha]

variable {p K H : ℕ}

/-- Remark 8.13 (1). In the pure-integer case, if the Dantzig-Wolfe ray variables vanish and the
master multipliers are binary, then the projected point is one of the original generators. -/
theorem dantzig_wolfe_point_eq_generator_of_binary_master_weights
    (v : Fin K → Fin p → ℝ)
    (r : Fin H → Fin p → ℝ)
    {lam : Fin K → ℝ}
    {mu : Fin H → ℝ}
    (hbin : binary_master_weights lam)
    (hmu : ∀ h, mu h = 0) :
    ∃ k, dantzig_wolfe_point v r lam mu = v k := by
  rcases sum_smul_eq_generator_of_binary_master_weights v hbin with ⟨k, hk⟩
  -- The ray part disappears because all ray coefficients are zero.
  have hsumMuZero : ∑ h, mu h • r h = 0 := by
    refine Finset.sum_eq_zero ?_
    intro h hh
    simp [hmu h]
  refine ⟨k, ?_⟩
  -- After removing the ray contribution, the Dantzig-Wolfe point is the selected generator.
  calc
    dantzig_wolfe_point v r lam mu = (∑ j, lam j • v j) + ∑ h, mu h • r h := rfl
    _ = (∑ j, lam j • v j) + 0 := by rw [hsumMuZero]
    _ = ∑ j, lam j • v j := by simp
    _ = v k := hk

/-- The projection of the traveling-salesman binary master is the set of Hamiltonian-tour
incidence vectors. -/
def traveling_salesman_binary_master_projection (n : ℕ) :
    Set (complete_graph_edges n → ℝ) :=
  {x |
    ∃ lam : Equiv.Perm (Fin n) → ℝ,
      binary_master_weights lam ∧
        x = ∑ σ, lam σ • hamiltonian_tour_incidence_vector σ}

/-- Membership in `traveling_salesman_binary_master_projection n` is exactly the existence of a
binary multiplier family summing to `1` whose weighted sum equals `x`. -/
theorem mem_traveling_salesman_binary_master_projection_iff
    {n : ℕ} {x : complete_graph_edges n → ℝ} :
    x ∈ traveling_salesman_binary_master_projection n ↔
      ∃ lam : Equiv.Perm (Fin n) → ℝ,
        binary_master_weights lam ∧
          x = ∑ σ, lam σ • hamiltonian_tour_incidence_vector σ :=
  Iff.rfl

/-- Remark 8.13 (2). Replacing the traveling-salesman master multipliers by binary variables makes
the projection equal to the set of Hamiltonian-tour incidence vectors. -/
theorem traveling_salesman_binary_master_projection_eq_tour_range
    (n : ℕ) :
    traveling_salesman_binary_master_projection n =
      Set.range (fun σ : Equiv.Perm (Fin n) ↦ hamiltonian_tour_incidence_vector σ) := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨lam, hbin, rfl⟩
    -- Binary master weights collapse the weighted tour sum to a single Hamiltonian tour vector.
    rcases
        sum_smul_eq_generator_of_binary_master_weights
          (fun σ : Equiv.Perm (Fin n) ↦ hamiltonian_tour_incidence_vector σ) hbin with
      ⟨σ, hσ⟩
    exact ⟨σ, hσ.symm⟩
  · rintro ⟨σ, rfl⟩
    classical
    refine ⟨fun τ : Equiv.Perm (Fin n) ↦ if τ = σ then 1 else 0, ?_, ?_⟩
    · -- The reverse inclusion uses the one-hot binary master family at `σ`.
      exact binary_master_weights_single σ
    · -- The one-hot weighted sum evaluates to the chosen Hamiltonian tour vector.
      symm
      rw [Finset.sum_eq_single σ]
      · simp
      · intro τ hτ hτσ
        simp [hτσ]
      · intro hσ
        exact False.elim (hσ (by simp))

/-- The convex hull of the traveling-salesman binary master projection is the traveling salesman
polytope. -/
theorem convexHull_traveling_salesman_binary_master_projection_eq_travelingSalesmanPolytope
    (n : ℕ) :
    convexHull ℝ (traveling_salesman_binary_master_projection n) =
      travelingSalesmanPolytope n := by
  rw [traveling_salesman_binary_master_projection_eq_tour_range,
    travelingSalesmanPolytope_eq_convexHull]

end Remark813

/-- When every point of Q is listed, a one-hot family realizes every
point, even if some columns are repeated. Any further constraints on x
can be intersected on both sides. -/
theorem binary_master_projection_eq {α β : Type*} [Fintype α] [AddCommMonoid β]
    [Module ℝ β] (v : α → β) (Q : Set β) (hv : Set.range v = Q) :
    {x | ∃ l : α → ℝ, binary_master_weights l ∧ x = ∑ a, l a • v a} = Q := by
  classical
  rw [← hv]
  ext x
  constructor
  · rintro ⟨l,hl,rfl⟩
    obtain ⟨a,ha⟩ := sum_smul_eq_generator_of_binary_master_weights v hl
    exact ⟨a, ha.symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,binary_master_weights_single a,by simp⟩

namespace HeldKarp813

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (δ : V → Finset E) (root : V)

def ends (S : Finset V) (e : E) := (S.filter fun i => e ∈ δ i).card

def inside (S : Finset V) (T : Finset E) := T.filter fun e => ends δ S e = 2

def cut (S : Finset V) (T : Finset E) := T.filter fun e => ends δ S e = 1

/-- Root degree two, and the spanning-tree cardinality and forest inequalities
on the remaining vertices. -/
def oneTree (T : Finset E) : Prop :=
  (δ root ∩ T).card = 2 ∧ T.card = Fintype.card V ∧
    ∀ S : Finset V, S.Nonempty → root ∉ S → (inside δ S T).card < S.card

/-- Degree and subtour-elimination cut formulation of a tour. -/
def tour (T : Finset E) : Prop :=
  (∀ i, (δ i ∩ T).card = 2) ∧
    ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (cut δ S T).card

/- Each edge of the undirected graph has exactly two endpoints. -/
variable (he : ∀ e, ends δ Finset.univ e = 2)

include he in
omit [Fintype E] in
lemma sum_ends (S : Finset V) (e : E) :
    ends δ S e + ends δ Sᶜ e = 2 := by
  unfold ends
  rw [← Finset.card_union_of_disjoint]
  · rw [← Finset.filter_union, Finset.union_compl]
    exact he e
  · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      disjoint_compl_right

include he in
omit [Fintype E] in
lemma count (T : Finset E) (hd : ∀ i, (δ i ∩ T).card = 2) (S : Finset V) :
    2*S.card = 2*(inside δ S T).card + (cut δ S T).card := by
  calc
    2*S.card = ∑ i ∈ S, (δ i ∩ T).card := by simp [hd,mul_comm]
    _ = ∑ i ∈ S, ∑ e ∈ T, if e ∈ δ i then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Finset.inter_comm]
    _ = ∑ e ∈ T, ends δ S e := by
      rw [Finset.sum_comm]
      simp [ends]
    _ = ∑ e ∈ T, (2 * (if ends δ S e = 2 then 1 else 0) +
          (if ends δ S e = 1 then 1 else 0)) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      have h := sum_ends δ he S e
      split_ifs <;> omega
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simp [inside,cut]

include he in
omit [Fintype E] in
theorem degree_slice (T : Finset E) :
    (oneTree δ root T ∧ ∀ i, i ≠ root → (δ i ∩ T).card = 2) ↔ tour δ T := by
  constructor
  · rintro ⟨⟨hr,_,hf⟩,hd⟩
    have hall (i : V) : (δ i ∩ T).card = 2 := by
      by_cases h : i = root
      · exact h.symm ▸ hr
      · exact hd i h
    have hc (S : Finset V) (hn : S.Nonempty) (hs : root ∉ S) : 2 ≤ (cut δ S T).card := by
      have h := count δ he T hall S
      have h' := hf S hn hs
      omega
    refine ⟨hall,fun S hn hs => ?_⟩
    by_cases hrS : root ∈ S
    · have hcut : cut δ S T = cut δ Sᶜ T := by
        apply Finset.filter_congr
        intro e _
        have h := sum_ends δ he S e
        omega
      rw [hcut]
      exact hc _ (by by_contra hn; apply hs; simpa using Finset.not_nonempty_iff_eq_empty.mp hn) (by simp [hrS])
    · exact hc _ hn hrS
  · rintro ⟨hd,hc⟩
    refine ⟨⟨hd root,?_,?_⟩,fun i _ => hd i⟩
    · have h := count δ he T hd Finset.univ
      simp [inside,cut,he] at h
      omega
    · intro S hn hr
      have h := count δ he T hd S
      have h' := hc S hn (by rintro rfl; simp at hr)
      omega

noncomputable def family : Finset (Finset E) := by
  classical
  exact Finset.univ.filter (oneTree δ root)

omit [DecidableEq V] in
@[simp] lemma mem_family (T : Finset E) : T ∈ family δ root ↔ oneTree δ root T := by
  classical
  simp [family]

include he in
/-- Binary restriction of (8.15), at each attainable total cost. The columns
are all one-trees, before imposing the remaining degree equations. -/
theorem binary_master_iff_tour (c : E → ℝ) (z : ℝ) :
    (∃ l ∈ held_karp_dantzig_wolfe_feasible_set root δ (family δ root),
      (∀ T ∈ family δ root, l T = 0 ∨ l T = 1) ∧
      held_karp_dantzig_wolfe_objective c (family δ root) l = z) ↔
    ∃ T, tour δ T ∧ T.sum c = z := by
  classical
  constructor
  · rintro ⟨l,⟨hd,hs,_⟩,hb,hz⟩
    have hbin : binary_master_weights (fun t : family δ root => l t.val) := by
      refine ⟨?_,fun t => hb _ t.property⟩
      rw [Finset.univ_eq_attach,Finset.sum_attach,hs]
    obtain ⟨T,ht,hu⟩ := existsUnique_eq_one_of_binary_master_weights hbin
    have hsum (g : Finset E → ℝ) : ∑ U ∈ family δ root, g U * l U = g T.val := by
      rw [Finset.sum_eq_single_of_mem _ T.property]
      · change l T.val = 1 at ht; rw [ht,mul_one]
      · intro U hm hn
        rcases hb U hm with h|h
        · rw [h,mul_zero]
        · exact (hn (congrArg Subtype.val (hu ⟨U,hm⟩ h))).elim
    refine ⟨T.val,(degree_slice δ root he _).mp ⟨(mem_family _ _ _).mp T.property,?_⟩,
      (hsum (one_tree_cost c)).symm.trans hz⟩
    intro i hi
    have hi' := (hsum (fun U => ((δ i ∩ U).card : ℝ))).symm.trans (hd i hi)
    exact_mod_cast hi'
  · rintro ⟨T,ht,rfl⟩
    obtain ⟨hm,hd⟩ := (degree_slice δ root he T).mpr ht
    have hmem := (mem_family _ _ _).mpr hm
    refine ⟨fun U => if U = T then 1 else 0,⟨?_,?_,?_⟩,?_,?_⟩
    · intro i hi
      simp [hmem,hd i hi]
    · simp [hmem]
    · intro U _
      by_cases h : U = T <;> simp [h]
    · intro U _
      by_cases h : U = T <;> simp [h]
    · simp [held_karp_dantzig_wolfe_objective,one_tree_cost,hmem]

end HeldKarp813
