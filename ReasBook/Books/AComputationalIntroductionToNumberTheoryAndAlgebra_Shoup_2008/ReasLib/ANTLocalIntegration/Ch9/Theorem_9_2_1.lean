/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_7
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_2_ExecutionPath

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_6_ExactPathSpan
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_1_ExecutionDistribution
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The prefix-free Kraft bound for exact execution paths (Theorem 9.2.1 / source Theorem 9.1)

The source proves that for the set `Ω` of all exact execution paths of a probabilistic algorithm
`A` on input `x`, the path weights `2^{-|ω|}` sum to at most one. Its proof notes that "the only
property of `Ω` that really matters in the proof of this theorem is that it is prefix free": no
exact execution path is a proper prefix of another. The proof bounds the partial sums
`α_k := ∑_{ω ∈ Ω, |ω| ≤ k} 2^{-|ω|} ≤ 1` by comparing them with the complete paths `C_k` of
length `k` (`α_k = 2^{-k} |C_k|` and `|C_k| ≤ 2^k`), and then takes the limit `k → ∞`.

This module owns the source's prefix-freeness predicate `IsPrefixFree` on execution-path sets,
the finite-stage weight `levelSum` with its companion lemmas, the full bound
`tsum_weight_le_one` (the source's conclusion in both its sum and halting-probability readings),
and the transport of the bound to the §9.1.1 `ExecutionDistribution` carried by the same weighted
sum.

The source's printed label of this theorem is Theorem 9.1; the item label is Theorem 9.2.1.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

universe v

namespace ProbabilisticAlgorithm

/-- The carrier of all exact execution paths of `A` on `x`, as in §9.1.2: a path of length `ℓ` is
a bit string `ExecutionPath ℓ` presented together with its length `ℓ`, i.e. the dependent sum
`Σ ℓ, ExecutionPath ℓ`. The existing `ExecutionPath.toList` supplies the bit string and its
length `|ω|`; no angle-bracket pair notation is used for this carrier. -/
abbrev AllExactPaths : Type := Σ ℓ : ℕ, ExecutionPath ℓ

/-- The source's weight `2^{-|ω|}` of an exact execution path `ω`, as a real number. -/
noncomputable abbrev pathWeight (ω : AllExactPaths) : ℝ := (2 : ℝ) ^ (-(ω.1 : ℤ))

/-- The source's *prefix-free* property of a set of exact execution paths: no exact path in the
set is a proper prefix of any other, i.e. whenever `ω` is a prefix of `ω'` as bit strings, the two
have the same length. -/
def IsPrefixFree (Ω : Set AllExactPaths) : Prop :=
  ∀ ⦃ω ω' : AllExactPaths⦄, ω ∈ Ω → ω' ∈ Ω → ω.2.toList <+: ω'.2.toList → ω.1 = ω'.1

/-- Specification of `IsPrefixFree` as the source's "no exact execution path is a proper prefix
of any other exact execution path". -/
theorem isPrefixFree_iff ⦃Ω : Set AllExactPaths⦄ :
    IsPrefixFree Ω ↔ ∀ ⦃ω ω' : AllExactPaths⦄,
      ω ∈ Ω → ω' ∈ Ω → ω.2.toList <+: ω'.2.toList → ω.1 = ω'.1 :=
  Iff.rfl

/-- Elimination form used in the source's counting step: a prefix `ω` of a longer path `ω'` cannot
both lie in a prefix-free set `Ω`. -/
theorem not_prefix_of_prefixFree {Ω : Set AllExactPaths} (hΩ : IsPrefixFree Ω)
    {ω ω' : AllExactPaths} (hω : ω ∈ Ω) (hω' : ω' ∈ Ω)
    (hpre : ω.2.toList <+: ω'.2.toList) (hlen : ω.1 ≠ ω'.1) : False :=
  hlen (hΩ hω hω' hpre)

/-- The source's partial sum `α_k`, the total weight `∑_{ω ∈ Ω, |ω| ≤ k} 2^{-|ω|}` of the exact
paths of `Ω` of length at most `k`, written as the finite sum over the paths of length `≤ k`. -/
noncomputable def levelSum (Ω : Set AllExactPaths) (k : ℕ) : ℝ :=
  ∑ ω ∈ (Finset.range (k + 1)).sigma (fun ℓ ↦ (Finset.univ : Finset (ExecutionPath ℓ))),
    Ω.indicator pathWeight ⟨ω.1, ω.2⟩

/-- The total weight `α := ∑_{ω ∈ Ω} 2^{-|ω|}` of the exact paths in `Ω`, the sum bounded by
the prefix-free Kraft bound. -/
noncomputable def totalWeight (Ω : Set AllExactPaths) : ℝ :=
  ∑' ω : AllExactPaths, Ω.indicator pathWeight ω

/-- The finite-stage bound (source display (9.1)): for a prefix-free `Ω`, the partial sum
`α_k = ∑_{ω ∈ Ω, |ω| ≤ k} 2^{-|ω|}` is at most one. -/
theorem levelSum_le_one (Ω : Set AllExactPaths) (hΩ : IsPrefixFree Ω) (k : ℕ) :
    levelSum Ω k ≤ 1 :=
  by
    classical
    let F : Finset AllExactPaths := (Finset.range (k + 1)).sigma (fun a => Finset.univ)
    let C := F.filter (fun a => a ∈ Ω)
    let T := C.sigma (fun a => (Finset.univ : Finset (ExecutionPath (k - a.1))))
    let enc : (Σ a : AllExactPaths, ExecutionPath (k - a.1)) → List Bool :=
      fun p => p.1.2.toList ++ p.2.toList
    let U := (Finset.univ : Finset (ExecutionPath k)).image (fun w => List.ofFn w)
    have hlen {a : AllExactPaths} (ha : a ∈ C) : a.1 ≤ k := by
      have ha' : a ∈ F := (Finset.mem_filter.mp ha).1
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp ha').1)
    have hlist {a : ℕ} (w : ExecutionPath a) : w.toList.length = a := List.length_ofFn
    have hex (l : List Bool) (n : ℕ) (hn : l.length = n) : ∃ w : ExecutionPath n, List.ofFn w = l := by
      subst n
      exact ⟨l.get, List.ofFn_get l⟩
    have hsub : T.image enc ⊆ U := by
      intro l hl
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hl
      have h := hlen (Finset.mem_sigma.mp ht).1
      have htlen : (enc t).length = k := by
        dsimp only [enc]
        rw [List.length_append, hlist, hlist, Nat.add_sub_of_le h]
      obtain ⟨w, hw⟩ := hex _ k htlen
      exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw⟩
    have hcode (p q : AllExactPaths) (h : p.2.toList = q.2.toList) : p = q := by
      obtain ⟨a, x⟩ := p
      obtain ⟨b, y⟩ := q
      have hl : a = b := (hlist x).symm.trans ((congrArg List.length h).trans (hlist y))
      subst b
      have he : x = y := List.ofFn_injective h
      exact congrArg (fun w : ExecutionPath a => (⟨a, w⟩ : AllExactPaths)) he
    have hinj : Set.InjOn enc (↑T : Set (Σ a : AllExactPaths, ExecutionPath (k - a.1))) := by
      rintro ⟨p, u⟩ hp ⟨q, v⟩ hq he
      have hpΩ : p ∈ Ω := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2
      have hqΩ : q ∈ Ω := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).1).2
      have hpref : p.2.toList <+: enc ⟨p,u⟩ := List.prefix_append _ _
      have hqref : q.2.toList <+: enc ⟨p,u⟩ := he.symm ▸ List.prefix_append _ _
      have hpeq : p = q := by
        rcases List.prefix_or_prefix_of_prefix hpref hqref with hpq | hqp
        · apply hcode
          exact hpq.eq_of_length ((hlist p.2).trans ((hΩ hpΩ hqΩ hpq).trans (hlist q.2).symm))
        · apply (hcode q p _).symm
          exact hqp.eq_of_length ((hlist q.2).trans ((hΩ hqΩ hpΩ hqp).trans (hlist p.2).symm))
      subst q
      have huv : u = v := List.ofFn_injective (List.append_cancel_left he)
      exact congrArg (fun w : ExecutionPath (k - p.1) => (⟨p,w⟩ : Σ a : AllExactPaths, ExecutionPath (k - a.1))) huv
    have hcard : T.card ≤ 2 ^ k := by
      calc
        T.card = (T.image enc).card := (Finset.card_image_iff.mpr hinj).symm
        _ ≤ U.card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (ExecutionPath k)).card := Finset.card_image_le
        _ = _ := by simp [Fintype.card_fun]
    have hsum : levelSum Ω k = (T.card : ℝ) / 2 ^ k := by
      calc
        _ = ∑ a ∈ C, pathWeight a := by
          unfold levelSum
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl (fun a _ => by simp [Set.indicator])
        _ = _ := by
          rw [Finset.card_sigma, Nat.cast_sum, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro a ha
          have hpow : (2 : ℝ) ^ k = 2 ^ a.1 * 2 ^ (k - a.1) := by
            rw [← pow_add, Nat.add_sub_of_le (hlen ha)]
          simp only [pathWeight, zpow_neg, zpow_natCast, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
          rw [hpow]
          field_simp
    rw [hsum]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast hcard

/-- The monotonicity step of the source's limit argument: the partial sums `α_k` are monotone
in `k`. -/
theorem levelSum_mono (Ω : Set AllExactPaths) :
    Monotone (levelSum Ω) :=
  by
    intro a b hab
    unfold levelSum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Finset.mem_sigma] at hp ⊢
      exact ⟨Finset.mem_range.mpr (by
        have h := Finset.mem_range.mp hp.1
        omega), hp.2⟩
    · intro p hp hnot
      exact Set.indicator_nonneg (fun q hq => zpow_nonneg (by norm_num) _) _

/-- The source's limit step: `∑_{ω ∈ Ω} 2^{-|ω|} = lim_{k → ∞} α_k`. -/
theorem totalWeight_eq_lim_levelSum (Ω : Set AllExactPaths) (hΩ : IsPrefixFree Ω) :
    Filter.Tendsto (levelSum Ω) Filter.atTop (nhds (totalWeight Ω)) :=
  by
    classical
    let F (k : ℕ) : Finset AllExactPaths := (Finset.range (k + 1)).sigma (fun a => Finset.univ)
    have hs (s : Finset AllExactPaths) : s ⊆ F (s.sup Sigma.fst) := by
      intro a ha
      have h : a.1 ≤ s.sup Sigma.fst := Finset.le_sup ha
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h), Finset.mem_univ _⟩
    have hn : 0 ≤ Ω.indicator pathWeight := by
      intro a
      exact Set.indicator_nonneg (fun b _ => zpow_nonneg (by norm_num) _) a
    have hf : Summable (Ω.indicator pathWeight) := by
      apply summable_of_sum_le hn (c := 1)
      intro s
      exact (Finset.sum_le_sum_of_subset_of_nonneg (hs s) (fun a _ _ => hn a)).trans
        (levelSum_le_one Ω hΩ _)
    have hF : Filter.Tendsto F Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop.mpr
      intro s
      refine Filter.eventually_atTop.mpr ⟨s.sup Sigma.fst, fun k hk => ?_⟩
      intro a ha
      have hsup : a.1 ≤ s.sup Sigma.fst := Finset.le_sup ha
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hsup.trans hk)), Finset.mem_univ _⟩
    exact hf.hasSum.comp hF

/-- Theorem 9.2.1 (1): if `Ω` is a prefix-free set of exact execution paths, then the weights
`2^{-|ω|}` of its members sum to at most one. This is the source's bound
`∑_{ω ∈ Ω} 2^{-|ω|} ≤ 1`; the source's printed label is Theorem 9.1. -/
theorem tsum_weight_le_one (Ω : Set AllExactPaths) (hΩ : IsPrefixFree Ω) :
    totalWeight Ω ≤ 1 :=
  by
    exact le_of_tendsto (totalWeight_eq_lim_levelSum Ω hΩ)
      (Filter.Eventually.of_forall (levelSum_le_one Ω hΩ))

/-- Theorem 9.2.1 (2): the source's bound read through the §9.1.1 `ExecutionDistribution`.
If the sample space `Ω` of exact execution paths embeds via `path : Ω → AllExactPaths` into a
prefix-free set of exact paths `S` with `D.length ω = |path ω|`, then the point masses
`D.P {ω} = 2^{-|ω|}` of the exact execution paths sum to at most one: the halting probability
`α = ∑_{ω ∈ S} 2^{-|ω|} ≤ 1` in measure-mass form. -/
theorem ExecutionDistribution.mass_le_one {Ω : Type v} [MeasurableSpace Ω] [Fintype Ω]
    (D : ExecutionDistribution Ω) (path : Ω → AllExactPaths)
    (hlength : ∀ ω, D.length ω = (path ω).1)
    (hpath : Function.Injective path)
    (hΩ : IsPrefixFree (Set.range path : Set AllExactPaths)) :
    (∑ ω, D.P {ω}) ≤ 1 :=
  by
    classical
    let a : Ω → ℝ := fun w => pathWeight (path w)
    let f := (Finset.univ : Finset Ω).map ⟨path, hpath⟩
    let k := f.sup Sigma.fst
    let T : Finset AllExactPaths := (Finset.range (k + 1)).sigma (fun a => Finset.univ)
    have hs : f ⊆ T := by
      intro p hp
      have hk : p.1 ≤ k := Finset.le_sup hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), Finset.mem_univ _⟩
    have hn : 0 ≤ (Set.range path).indicator pathWeight := by
      intro p
      exact Set.indicator_nonneg (fun q _ => zpow_nonneg (by norm_num) _) p
    have hr : ∑ w, a w ≤ 1 := by
      calc
        ∑ w, a w = ∑ p ∈ f, (Set.range path).indicator pathWeight p := by
          rw [Finset.sum_map]
          apply Finset.sum_congr rfl
          intro w hw
          exact (Set.indicator_of_mem (Set.mem_range_self w) pathWeight).symm
        _ ≤ _ := by
          exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => hn p)).trans
            (levelSum_le_one (Set.range path) hΩ k)
    have he (w : Ω) : D.P {w} = ENNReal.ofReal (a w) := by
      rw [D.weight, hlength]
      dsimp [a, pathWeight]
      simp only [ENNReal.zpow_neg, zpow_neg, zpow_natCast]
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    simp only [he]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => zpow_nonneg (by norm_num) _),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr

end ProbabilisticAlgorithm

end

@[expose] public section
namespace AntStatements.Ch9

/-- Kraft bound on all words that actually reach the first halt at their final
instruction, including programs that have positive nontermination probability. -/
theorem source_exact_driven_haltingMass_le_one {S : Type*} (kind : S → SourceDriverKind)
    (next : Bool → S → S) (start : S) :
    sourceHaltingMass (sourceExactDrivenWords kind next start) ≤ 1 := by
      classical
      let P := sourceExactDrivenWords kind next start
      let Ω : Set ProbabilisticAlgorithm.AllExactPaths := {a | a.2.toList ∈ P}
      have hprefix (u v : List Bool) (hu : u ∈ P) (hv : v ∈ P) (h : u <+: v) :
          u.length = v.length := by
        obtain ⟨a, b, rfl, ha, _⟩ := hu
        obtain ⟨c, d, rfl, _, hc⟩ := hv
        by_contra hne
        have hlt : a.length < c.length := by
          have hab := lt_of_le_of_ne h.length_le hne
          simpa using hab
        have hp : a <+: c := by
          rcases List.prefix_or_prefix_of_prefix ((List.prefix_append a [b]).trans h) (List.prefix_append c [d]) with hab | hba
          · exact hab
          · exact False.elim ((not_le_of_gt hlt) hba.length_le)
        apply hc a.length hlt
        rwa [← List.prefix_iff_eq_take.mp hp]
      have hΩ : ProbabilisticAlgorithm.IsPrefixFree Ω := by
        intro a b ha hb h
        have he := hprefix a.2.toList b.2.toList ha hb h
        simpa only [ProbabilisticAlgorithm.ExecutionPath.toList, List.length_ofFn] using he
      let e : P → ProbabilisticAlgorithm.AllExactPaths := fun w => ⟨w.val.length, w.val.get⟩
      have hr (w : P) : (e w).2.toList = w.val := List.ofFn_get w.val
      have hi : Function.Injective e := by
        intro u v h
        apply Subtype.ext
        simpa only [hr] using congrArg (fun p : ProbabilisticAlgorithm.AllExactPaths => p.2.toList) h
      change (∑' w : P, sourceWordWeight w.val) ≤ 1
      rw [ENNReal.tsum_eq_iSup_sum]
      apply iSup_le
      intro s
      let F := s.map ⟨e, hi⟩
      let k := F.sup Sigma.fst
      let T : Finset ProbabilisticAlgorithm.AllExactPaths := (Finset.range (k + 1)).sigma fun a => Finset.univ
      have hs : F ⊆ T := by
        intro p hp
        have hk : p.1 ≤ k := Finset.le_sup hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), Finset.mem_univ _⟩
      have hn (a : ProbabilisticAlgorithm.AllExactPaths) : 0 ≤ Ω.indicator ProbabilisticAlgorithm.pathWeight a :=
        Set.indicator_nonneg (fun q _ => zpow_nonneg (by norm_num) _) a
      have hreal : ∑ w ∈ s, ProbabilisticAlgorithm.pathWeight (e w) ≤ 1 := by
        calc
          _ = ∑ p ∈ F, Ω.indicator ProbabilisticAlgorithm.pathWeight p := by
            rw [Finset.sum_map]
            apply Finset.sum_congr rfl
            intro w hw
            have hw' : e w ∈ Ω := by
              change (e w).2.toList ∈ P
              exact (hr w).symm ▸ w.property
            exact (Set.indicator_of_mem hw' ProbabilisticAlgorithm.pathWeight).symm
          _ ≤ _ := by
            exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => hn p)).trans
              (ProbabilisticAlgorithm.levelSum_le_one Ω hΩ k)
      have he (w : P) : sourceWordWeight w.val = ENNReal.ofReal (ProbabilisticAlgorithm.pathWeight (e w)) := by
        unfold sourceWordWeight
        simp only [ProbabilisticAlgorithm.pathWeight, e, ENNReal.zpow_neg, zpow_neg, zpow_natCast]
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      simp only [he]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => zpow_nonneg (by norm_num) _), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hreal

end AntStatements.Ch9
