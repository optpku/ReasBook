/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

universe u v w

open Filter
open scoped Topology

section CountableTightness

/- The net characterizations below quantify over index types in an arbitrary universe `w`, which can
be too small to index all weak neighborhoods of a point. They still hold, because the weak topology
of a normed space is countably tight (Kaplansky's theorem): a point in the weak closure of a set
lies in the weak closure of a countable subset, and a net in a countable set can be indexed by pairs
of a subset of `ℕ` and a natural number. -/

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A weak neighborhood of `x` is controlled by finitely many continuous functionals and one
tolerance. -/
private theorem mem_nhds_toWeakSpace_iff {x : E} {U : Set (WeakSpace ℝ E)} :
    U ∈ 𝓝 (toWeakSpace ℝ E x) ↔
      ∃ s : Finset (StrongDual ℝ E), ∃ r > 0,
        ∀ y : E, (∀ f ∈ s, |f (y - x)| < r) → toWeakSpace ℝ E y ∈ U := by
  refine ((topDualPairing ℝ E).flip.weakBilin_withSeminorms.mem_nhds_iff _ U).trans ?_
  refine exists_congr fun s ↦ exists_congr fun r ↦ and_congr_right fun hr ↦ ?_
  constructor
  · intro h y hy
    exact h ((Seminorm.mem_ball _).2 (Seminorm.finset_sup_apply_lt hr hy))
  · intro h y hy
    exact h y fun f hf ↦ (Seminorm.le_finset_sup_apply hf).trans_lt ((Seminorm.mem_ball _).1 hy)

/-- If `x` lies in the weak closure of `S`, then finitely many points of `S` approximate `x` on all
`k`-tuples of functionals of norm at most `R` at once. -/
private theorem exists_finite_approx_of_mem_closure {S : Set E} {x : E}
    (hx : toWeakSpace ℝ E x ∈ closure (toWeakSpace ℝ E '' S)) (k R m : ℕ) :
    ∃ F ⊆ S, F.Finite ∧ ∀ f : Fin k → StrongDual ℝ E, (∀ i, ‖f i‖ ≤ R) →
      ∃ y ∈ F, ∀ i, |f i (y - x)| < 1 / ((m : ℝ) + 1) := by
  classical
  -- By the Banach--Alaoglu theorem, these tuples form a compact set for the weak-* topology.
  have hcompact : IsCompact (Set.univ.pi fun _ : Fin k ↦
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) R) :=
    isCompact_univ_pi fun _ ↦ WeakDual.isCompact_closedBall 0 R
  -- The tuples that are well approximated by a given point form an open set.
  let V : E → Set (Fin k → WeakDual ℝ E) := fun y ↦ {f | ∀ i, |f i (y - x)| < 1 / ((m : ℝ) + 1)}
  have hopen : ∀ y ∈ S, IsOpen (V y) := fun y _ ↦ by
    simp only [V, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt
      ((WeakDual.eval_continuous (y - x)).comp (continuous_apply i)).abs continuous_const
  -- Since `x` is in the weak closure of `S`, the open sets given by the points of `S` cover.
  have hcover : (Set.univ.pi fun _ : Fin k ↦
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) R) ⊆ ⋃ y ∈ S, V y := by
    intro f _
    have hU : toWeakSpace ℝ E '' {y | f ∈ V y} ∈ 𝓝 (toWeakSpace ℝ E x) := by
      refine mem_nhds_toWeakSpace_iff.2 ⟨Finset.univ.image fun i ↦ WeakDual.toStrongDual (f i),
        1 / ((m : ℝ) + 1), by positivity, fun y hy ↦ ⟨y, fun i ↦ ?_, rfl⟩⟩
      exact hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    obtain ⟨_, ⟨y, hyV, rfl⟩, z, hzS, hzy⟩ := mem_closure_iff_nhds.1 hx _ hU
    rw [(toWeakSpace ℝ E).injective hzy] at hzS
    exact Set.mem_biUnion hzS hyV
  obtain ⟨F, hFS, hF, hsub⟩ := hcompact.elim_finite_subcover_image hopen hcover
  refine ⟨F, hFS, hF, fun f hf ↦ ?_⟩
  have hmem : (fun i ↦ StrongDual.toWeakDual (f i)) ∈ Set.univ.pi fun _ : Fin k ↦
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) R := fun i _ ↦ by
    simpa using hf i
  obtain ⟨y, hyF, hy⟩ := Set.mem_iUnion₂.1 (hsub hmem)
  exact ⟨y, hyF, hy⟩

/-- Kaplansky's theorem: a point in the weak closure of a set lies in the weak closure of a
countable subset. -/
private theorem exists_countable_subset_mem_closure_toWeakSpace {S : Set E} {x : E}
    (hx : toWeakSpace ℝ E x ∈ closure (toWeakSpace ℝ E '' S)) :
    ∃ C ⊆ S, C.Countable ∧ toWeakSpace ℝ E x ∈ closure (toWeakSpace ℝ E '' C) := by
  choose F hFS hFfin hF using exists_finite_approx_of_mem_closure hx
  refine ⟨⋃ (k) (R) (m), F k R m, ?_, ?_, mem_closure_iff_nhds.2 fun U hU ↦ ?_⟩
  · exact Set.iUnion_subset fun k ↦ Set.iUnion_subset fun R ↦ Set.iUnion_subset fun m ↦ hFS k R m
  · exact Set.countable_iUnion fun k ↦ Set.countable_iUnion fun R ↦ Set.countable_iUnion fun m ↦
      (hFfin k R m).countable
  -- A given weak neighborhood uses finitely many functionals; bound their norms and the tolerance.
  obtain ⟨s, r, hr, hs⟩ := mem_nhds_toWeakSpace_iff.1 hU
  obtain ⟨R, hR⟩ := exists_nat_ge (∑ f ∈ s, ‖f‖)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
  obtain ⟨y, hyF, hy⟩ := hF s.card R m (fun i ↦ (s.equivFin.symm i : StrongDual ℝ E)) fun i ↦
    (Finset.single_le_sum (fun f _ ↦ norm_nonneg f) (s.equivFin.symm i).2).trans hR
  refine ⟨toWeakSpace ℝ E y, hs y fun f hf ↦ ?_, y, ?_, rfl⟩
  · have hyf := hy (s.equivFin ⟨f, hf⟩)
    rw [Equiv.symm_apply_apply] at hyf
    exact hyf.trans hm
  · exact Set.mem_iUnion.2 ⟨_, Set.mem_iUnion.2 ⟨_, Set.mem_iUnion.2 ⟨_, hyF⟩⟩⟩

/-- Index type of a net that converges along a filter `F` on `ℕ`: a member of `F` together with one
of its points. It can be placed in any universe. -/
private structure FilterPoint (F : Filter ℕ) : Type w where
  /-- A member of the filter. -/
  carrier : Set ℕ
  mem_filter : carrier ∈ F
  /-- A point of that member. -/
  point : ℕ
  point_mem : point ∈ carrier

namespace FilterPoint

variable (F : Filter ℕ)

/-- The order is reverse inclusion of the members of the filter. -/
private instance : Preorder (FilterPoint.{w} F) :=
  Preorder.lift fun a ↦ OrderDual.toDual a.carrier

private instance [F.NeBot] : IsDirectedOrder (FilterPoint.{w} F) where
  directed a b := by
    have hab := inter_mem a.mem_filter b.mem_filter
    obtain ⟨n, hn⟩ := nonempty_of_mem hab
    exact ⟨⟨_, hab, n, hn⟩, Set.inter_subset_left, Set.inter_subset_right⟩

private instance [F.NeBot] : Nonempty (FilterPoint.{w} F) :=
  let ⟨n, hn⟩ := nonempty_of_mem (univ_mem (f := F))
  ⟨⟨_, univ_mem, n, hn⟩⟩

/-- The chosen points converge along the filter. -/
private theorem tendsto_point [F.NeBot] :
    Tendsto (point : FilterPoint.{w} F → ℕ) atTop F := fun U hU ↦ by
  obtain ⟨n, hn⟩ := nonempty_of_mem hU
  refine mem_map.2 (mem_of_superset (mem_atTop (⟨U, hU, n, hn⟩ : FilterPoint.{w} F))
    fun a (ha : a.carrier ⊆ U) ↦ ha a.point_mem)

end FilterPoint

/-- A point in the closure of a countable set is the limit of a net in that set, with an index type
in any prescribed universe. -/
private theorem exists_net_tendsto_of_mem_closure_countable {X : Type u} [TopologicalSpace X]
    {C : Set X} (hC : C.Countable) {x : X} (hx : x ∈ closure C) :
    ∃ (A : Type w) (_ : Preorder A) (_ : IsDirectedOrder A) (_ : Nonempty A) (ξ : A → X),
      (∀ a, ξ a ∈ C) ∧ Tendsto ξ atTop (𝓝 x) := by
  obtain ⟨g, rfl⟩ := hC.exists_eq_range (closure_nonempty_iff.1 ⟨x, hx⟩)
  haveI : (comap g (𝓝 x)).NeBot :=
    comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 hx)
  exact ⟨FilterPoint.{w} (comap g (𝓝 x)), inferInstance, inferInstance, inferInstance,
    fun a ↦ g a.point, fun a ↦ ⟨_, rfl⟩, tendsto_comap.comp (FilterPoint.tendsto_point _)⟩

/-- A point in the weak closure of a set is the weak limit of a net in that set, with an index type
in any prescribed universe. -/
private theorem exists_net_tendsto_toWeakSpace {S : Set E} {x : E}
    (hx : toWeakSpace ℝ E x ∈ closure (toWeakSpace ℝ E '' S)) :
    ∃ (A : Type w) (_ : Preorder A) (_ : IsDirectedOrder A) (_ : Nonempty A) (ξ : A → E),
      (∀ a, ξ a ∈ S) ∧
        Tendsto (fun a ↦ toWeakSpace ℝ E (ξ a)) atTop (𝓝 (toWeakSpace ℝ E x)) := by
  obtain ⟨C, hCS, hC, hxC⟩ := exists_countable_subset_mem_closure_toWeakSpace hx
  obtain ⟨A, hpre, hdir, hne, ζ, hζC, hζ⟩ :=
    exists_net_tendsto_of_mem_closure_countable.{u, w} (hC.image _) hxC
  choose ξ hξC hξ using hζC
  exact ⟨A, hpre, hdir, hne, ξ, fun a ↦ hCS (hξC a), by simpa only [hξ] using hζ⟩

end CountableTightness

variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Text 2.0.14 (1): a map on a subset of a real Hilbert space is weakly continuous when it is
continuous from the weak subspace topology on the domain to the weak topology on the codomain. -/
def WeaklyContinuous {D : Set H} (T : D → K) : Prop :=
  letI : TopologicalSpace D :=
    TopologicalSpace.induced (fun x : D ↦ toWeakSpace ℝ H x) inferInstance
  Continuous fun x : D ↦ toWeakSpace ℝ K (T x)

-- Proof sketch: unfold `WeaklyContinuous`; continuity at `x` is convergence along the trace on `D`
-- of the weak neighborhoods of `x`, which every weakly convergent net refines. Conversely, if
-- continuity fails at `x`, then `x` lies in the weak closure of the points of `D` whose images stay
-- outside some weak neighborhood of `T x`, and a net of such points contradicts the hypothesis.
/-- Weak continuity on a subset is equivalent to preservation of weak convergence along every
directed net in that subset. -/
theorem weaklyContinuous_iff_forall_net_tendsto {D : Set H} {T : D → K} :
    WeaklyContinuous T ↔
      ∀ {A : Type w} [Preorder A] [IsDirectedOrder A] (ξ : A → D) (x : D),
        Tendsto
            (fun a ↦ toWeakSpace ℝ H (ξ a : H))
            atTop
            (𝓝 (toWeakSpace ℝ H (x : H))) →
          Tendsto
            (fun a ↦ toWeakSpace ℝ K (T (ξ a)))
            atTop
            (𝓝 (toWeakSpace ℝ K (T x))) := by
  have hnhds : WeaklyContinuous T ↔ ∀ x : D,
      Tendsto (fun y : D ↦ toWeakSpace ℝ K (T y))
        (comap (fun y : D ↦ toWeakSpace ℝ H y) (𝓝 (toWeakSpace ℝ H x)))
        (𝓝 (toWeakSpace ℝ K (T x))) := by
    simp only [WeaklyContinuous, continuous_iff_continuousAt, ContinuousAt, nhds_induced]
  rw [hnhds]
  constructor
  · intro hT A _ _ ξ x hξ
    exact (hT x).comp (tendsto_comap_iff.2 hξ)
  · intro hnet x
    by_contra hx
    obtain ⟨V, hV, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hx
    -- The points of `D` mapped outside `V` accumulate weakly at `x`.
    have hclosure : toWeakSpace ℝ H (x : H) ∈
        closure (toWeakSpace ℝ H '' ((↑) '' {y : D | toWeakSpace ℝ K (T y) ∉ V})) := by
      refine mem_closure_iff_frequently.2 ((frequently_comap.1 hfreq).mono ?_)
      rintro _ ⟨y, rfl, hy⟩
      exact ⟨y, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨A, _, _, _, ξ, hξV, hξ⟩ := exists_net_tendsto_toWeakSpace.{u, w} hclosure
    choose ζ hζV hζ using hξV
    have hlim := hnet ζ x (by simpa only [hζ] using hξ)
    obtain ⟨a, ha⟩ := (hlim.eventually_mem hV).exists
    exact hζV a ha

/-- Text 2.0.14 (2): an extended-real-valued function is weakly lower semicontinuous at `x` when
it is lower semicontinuous at `x` for the weak topology on the Hilbert space. -/
def WeaklyLowerSemicontinuousAt (f : H → EReal) (x : H) : Prop :=
  LowerSemicontinuousAt (f ∘ (toWeakSpace ℝ H).symm) (toWeakSpace ℝ H x)

-- Proof sketch: weak lower semicontinuity at `x` is the liminf inequality along the filter of weak
-- neighborhoods of `x`, which every weakly convergent net refines. Conversely, if that inequality
-- fails, then `x` lies in the weak closure of `{y | f y < c}` for some `c < f x`, and a net in this
-- set contradicts the hypothesis.
/-- Weak lower semicontinuity at a point is equivalent to the liminf inequality along every weakly
convergent directed net. -/
theorem weaklyLowerSemicontinuousAt_iff_forall_net_le_liminf
    (f : H → EReal) (x : H) :
    WeaklyLowerSemicontinuousAt f x ↔
      ∀ {A : Type w} [Preorder A] [IsDirectedOrder A] (ξ : A → H),
        Tendsto
            (fun a ↦ toWeakSpace ℝ H (ξ a))
            atTop
            (𝓝 (toWeakSpace ℝ H x)) →
          f x ≤ Filter.liminf (fun a ↦ f (ξ a)) atTop := by
  rw [WeaklyLowerSemicontinuousAt, lowerSemicontinuousAt_iff_le_liminf]
  constructor
  · intro hf A _ _ ξ hξ
    exact hf.trans (liminf_le_liminf_of_le hξ)
  · intro hnet
    by_contra hf
    obtain ⟨c, hc, hcx⟩ := exists_between (not_le.1 hf)
    -- The points where `f < c` accumulate weakly at `x`.
    have hclosure : toWeakSpace ℝ H x ∈ closure (toWeakSpace ℝ H '' {y : H | f y < c}) := by
      have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hc
      exact mem_closure_iff_frequently.2 (hfreq.mono fun z hz ↦
        ⟨(toWeakSpace ℝ H).symm z, hz, LinearEquiv.apply_symm_apply _ z⟩)
    obtain ⟨A, _, _, _, ξ, hξc, hξ⟩ := exists_net_tendsto_toWeakSpace.{u, w} hclosure
    -- Along a net of such points the liminf is at most `c`.
    have hle : liminf (fun a ↦ f (ξ a)) atTop ≤ c :=
      liminf_le_of_frequently_le' (Eventually.of_forall fun a ↦ (hξc a).le).frequently
    exact absurd ((hnet ξ hξ).trans hle) (not_le.2 hcx)

/-- Text 2.0.14 (3): an extended-real-valued function is weakly lower semicontinuous when it is
lower semicontinuous for the weak topology on the Hilbert space. -/
def WeaklyLowerSemicontinuous (f : H → EReal) : Prop :=
  LowerSemicontinuous (f ∘ (toWeakSpace ℝ H).symm)

-- Proof sketch: this is the canonical theorem `lowerSemicontinuous_iff`, applied to the function
-- on `WeakSpace ℝ H` induced by `f`.
/-- Global weak lower semicontinuity is equivalent to pointwise weak lower semicontinuity. -/
theorem weaklyLowerSemicontinuous_iff_forall_weaklyLowerSemicontinuousAt
    (f : H → EReal) :
    WeaklyLowerSemicontinuous f ↔ ∀ x, WeaklyLowerSemicontinuousAt f x := by
  constructor
  · intro h x
    exact lowerSemicontinuous_iff.mp h (toWeakSpace ℝ H x)
  · intro h
    exact lowerSemicontinuous_iff.mpr fun x ↦ h ((toWeakSpace ℝ H).symm x)
