/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_47

open Filter

universe u

namespace Net

variable {A : Type u} [Nonempty A] [Preorder A] [IsDirectedOrder A]

omit [Nonempty A] [IsDirectedOrder A] in
/-- A value `L` is a cluster point of `ξ` as soon as `ξ` is frequently above every `l < L`,
frequently below every `u > L`, and frequently between any such `l` and `u`. -/
private theorem mapClusterPt_of_frequently {ξ : A → EReal} {L : EReal}
    (hlow : ∀ l < L, ∃ᶠ a in atTop, l < ξ a) (hhigh : ∀ u > L, ∃ᶠ a in atTop, ξ a < u)
    (hboth : ∀ l < L, ∀ u > L, ∃ᶠ a in atTop, l < ξ a ∧ ξ a < u) :
    MapClusterPt L atTop ξ := by
  refine mapClusterPt_iff_frequently.2 fun s hs ↦ ?_
  rcases eq_or_ne L ⊤ with rfl | htop
  · obtain ⟨l, hl⟩ := EReal.mem_nhds_top_iff.1 hs
    exact (hlow l (EReal.coe_lt_top l)).mono fun a ha ↦ hl ha
  rcases eq_or_ne L ⊥ with rfl | hbot
  · obtain ⟨u, hu⟩ := EReal.mem_nhds_bot_iff.1 hs
    exact (hhigh u (EReal.bot_lt_coe u)).mono fun a ha ↦ hu ha
  · have hbelow : ⊥ < L := bot_lt_iff_ne_bot.2 hbot
    have habove : L < ⊤ := lt_top_iff_ne_top.2 htop
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' ⟨⊥, hbelow⟩ ⟨⊤, habove⟩).1 hs
    exact (hboth l hl u hu).mono fun a ha ↦ hsub ha

private theorem mapClusterPt_liminf (ξ : A → EReal) :
    MapClusterPt (Filter.liminf ξ atTop) atTop ξ := by
  -- Eventually `ξ` exceeds every value below the limit inferior, and frequently it stays below
  -- every value above it.
  have hlow : ∀ l < Filter.liminf ξ atTop, ∀ᶠ a in atTop, l < ξ a := fun l hl ↦
    eventually_lt_of_lt_liminf hl
  have hhigh : ∀ u > Filter.liminf ξ atTop, ∃ᶠ a in atTop, ξ a < u := fun u hu ↦
    frequently_lt_of_liminf_lt (by isBoundedDefault) hu
  exact mapClusterPt_of_frequently (fun l hl ↦ (hlow l hl).frequently) hhigh fun l hl u hu ↦
    ((hhigh u hu).and_eventually (hlow l hl)).mono fun a ha ↦ ⟨ha.2, ha.1⟩

private theorem mapClusterPt_limsup (ξ : A → EReal) :
    MapClusterPt (Filter.limsup ξ atTop) atTop ξ := by
  -- Eventually `ξ` stays below every value above the limit superior, and frequently it exceeds
  -- every value below it.
  have hlow : ∀ l < Filter.limsup ξ atTop, ∃ᶠ a in atTop, l < ξ a := fun l hl ↦
    frequently_lt_of_lt_limsup (by isBoundedDefault) hl
  have hhigh : ∀ u > Filter.limsup ξ atTop, ∀ᶠ a in atTop, ξ a < u := fun u hu ↦
    eventually_lt_of_limsup_lt hu
  exact mapClusterPt_of_frequently hlow (fun u hu ↦ (hhigh u hu).frequently) fun l hl u hu ↦
    (hlow l hl).and_eventually (hhigh u hu)

/-- Fact 1.15 (1): the net of tail infima of an extended-real-valued net converges to its limit
inferior. -/
-- Proof sketch: use the tail formula for `Net.liminf ξ` as a supremum of the tail infima, note
-- that the tail-infimum net is monotone, and apply the monotone convergence theorem in the order
-- topology on `EReal`.
theorem tendsto_tailInf_liminf (ξ : A → EReal) :
    Tendsto (fun a ↦ sInf (ξ '' Set.Ici a)) atTop (nhds (Filter.liminf ξ atTop)) := by
  have hmono : Monotone fun a ↦ sInf (ξ '' Set.Ici a) := fun a b hab ↦
    sInf_le_sInf (Set.image_mono (Set.Ici_subset_Ici.2 hab))
  have hliminf : Filter.liminf ξ atTop = ⨆ a, sInf (ξ '' Set.Ici a) := by
    rw [atTop_basis.liminf_eq_iSup_iInf]
    simp only [iSup_pos, sInf_image]
  rw [hliminf]
  exact tendsto_atTop_iSup hmono

/-- Fact 1.15 (2): the net of tail suprema of an extended-real-valued net converges to its limit
superior. -/
-- Proof sketch: identify `Net.limsup ξ` with the infimum of the tail suprema, observe that the
-- tail-supremum net is monotone in the opposite direction, and conclude by antitone order
-- convergence.
theorem tendsto_tailSup_limsup (ξ : A → EReal) :
    Tendsto (fun a ↦ sSup (ξ '' Set.Ici a)) atTop (nhds (Filter.limsup ξ atTop)) := by
  have hanti : Antitone fun a ↦ sSup (ξ '' Set.Ici a) := fun a b hab ↦
    sSup_le_sSup (Set.image_mono (Set.Ici_subset_Ici.2 hab))
  have hlimsup : Filter.limsup ξ atTop = ⨅ a, sSup (ξ '' Set.Ici a) := by
    rw [atTop_basis.limsup_eq_iInf_iSup]
    simp only [iInf_pos, sSup_image]
  rw [hlimsup]
  exact tendsto_atTop_iInf hanti

/-- Fact 1.15 (3): an extended-real-valued net admits a subnet converging to its limit inferior.
-/
-- Proof sketch: apply the subnet characterization of cluster points to the limit inferior, using
-- the tail-infimum convergence and the order structure of `EReal` to show that `Net.liminf ξ` is a
-- cluster point of `ξ`, then extract a monotone cofinal reindexing map.
theorem exists_subnet_tendsto_liminf (ξ : A → EReal) :
    ∃ (B : Type u) (_ : Nonempty B) (_ : Preorder B) (_ : IsDirectedOrder B) (φ : B → A)
      (_ : Monotone φ) (_ : Tendsto φ atTop atTop),
        Tendsto (ξ ∘ φ) atTop (nhds (Filter.liminf ξ atTop)) := by
  rcases mapClusterPt_atTop_iff_exists_subnet_tendsto.mp (mapClusterPt_liminf ξ) with
    ⟨B, hB, hPreorder, hDirected, φ, hMonotone, hTendsto, hConv⟩
  exact ⟨B, hB, hPreorder, hDirected, φ, hMonotone, hTendsto, hConv⟩

/-- Fact 1.15 (4): an extended-real-valued net admits a subnet converging to its limit superior.
-/
-- Proof sketch: prove that `Net.limsup ξ` is a cluster point of `ξ` by combining the tail-supremum
-- convergence with the order topology on `EReal`, then invoke the cluster-point/subnet criterion
-- and record the monotone cofinal reindexing map.
theorem exists_subnet_tendsto_limsup (ξ : A → EReal) :
    ∃ (B : Type u) (_ : Nonempty B) (_ : Preorder B) (_ : IsDirectedOrder B) (φ : B → A)
      (_ : Monotone φ) (_ : Tendsto φ atTop atTop),
        Tendsto (ξ ∘ φ) atTop (nhds (Filter.limsup ξ atTop)) := by
  rcases mapClusterPt_atTop_iff_exists_subnet_tendsto.mp (mapClusterPt_limsup ξ) with
    ⟨B, hB, hPreorder, hDirected, φ, hMonotone, hTendsto, hConv⟩
  exact ⟨B, hB, hPreorder, hDirected, φ, hMonotone, hTendsto, hConv⟩

/-- Fact 1.15 (5): an extended-real-valued net converges to `x` exactly when its limit inferior and
limit superior both equal `x`. -/
-- Proof sketch: if `ξ` tends to `x`, use `Filter.Tendsto.liminf_eq` and
-- `Filter.Tendsto.limsup_eq`. For the converse, combine the tail-infimum and tail-supremum
-- convergence from (1) and (2) with the squeeze criterion in the order topology.
theorem tendsto_iff_liminf_eq_limsup_eq {x : EReal} (ξ : A → EReal) :
    Tendsto ξ atTop (nhds x) ↔
      Filter.liminf ξ atTop = x ∧ Filter.limsup ξ atTop = x := by
  constructor
  · intro hξ
    exact ⟨hξ.liminf_eq, hξ.limsup_eq⟩
  · rintro ⟨h_liminf, h_limsup⟩
    exact tendsto_of_liminf_eq_limsup h_liminf h_limsup

/-- Fact 1.15 (6): for a sequence, there is a subsequence converging to the limit inferior. -/
-- Proof sketch: specialize the subnet statement to `A = ℕ` and use that subnets of sequences can
-- be represented by strictly monotone maps `ℕ → ℕ`.
theorem exists_subsequence_tendsto_liminf (ξ : ℕ → EReal) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (ξ ∘ φ) atTop (nhds (Filter.liminf ξ atTop)) := by
  simpa using TopologicalSpace.FirstCountableTopology.tendsto_subseq (mapClusterPt_liminf ξ)

/-- Fact 1.15 (7): for a sequence, there is a subsequence converging to the limit superior. -/
-- Proof sketch: specialize the subnet statement to sequences and rewrite the resulting cofinal
-- monotone reindexing as a strictly monotone subsequence of `ℕ`.
theorem exists_subsequence_tendsto_limsup (ξ : ℕ → EReal) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (ξ ∘ φ) atTop (nhds (Filter.limsup ξ atTop)) := by
  simpa using TopologicalSpace.FirstCountableTopology.tendsto_subseq (mapClusterPt_limsup ξ)

end Net
