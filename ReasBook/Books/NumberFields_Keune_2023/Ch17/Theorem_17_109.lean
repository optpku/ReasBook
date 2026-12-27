/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Theorem_17_109_Cyclic
public import NumberFields_Keune_2023.Ch17.Theorem_17_83
public import NumberFields_Keune_2023.Ch17.Theorem_17_109_UpperBreak
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public noncomputable section
universe u
open scoped IsMulCommutative
open IntermediateField Set Topology Filter
namespace NumberField.Ramification
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
open NumberFieldText.Ch17 _root_.LocalField.NFArtin
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [FiniteDimensional F E] [IsAbelianGalois F E]
open LocalFormula
local notation "V" => ramificationFiltration F E
local notation "R" => ramificationGroupAt F E
local notation "p" => inverseHerbrandInt F E
local notation "φ" => herbrandPhi F E
local notation "Ψ" => psi (herbrandPhiHomeomorph F E)

section
variable (F E)

set_option maxHeartbeats 550000 in
lemma cyclic_no_drop [IsCyclic Gal(E/F)] (i : ℤ) (hi : -1 ≤ i) :
    ramificationFiltration F E (inverseHerbrandInt F E i + 1) =
    ramificationFiltration F E (inverseHerbrandInt F E (i+1)) := by
  letI : (v₀ F).HasExtension (v₀ E) := automatic
  have hp := inverse_int_rel F E
  let f := inverseHerbrandInt F E
  let G := ramificationFiltration F E
  let L := NormChain.layer F E
  let a := (L (i+1)).relIndex (L i)
  obtain ⟨ha,hb,_⟩ := NormChain.sandwich F E f hp i hi
  have hlevel := NormChain.exact_size_of_index F E f hp (cyclic_index F E) (cyclic_deep F E)
  have hmul : a * Nat.card (G (f (i+1))) = Nat.card (G (f i)) := by
    apply Nat.eq_of_mul_eq_mul_left (NormChain.layer_pos_of_index F E (cyclic_index F E) i)
    rw [← mul_assoc,mul_comm _ a,Subgroup.relIndex_mul_index (NormChain.layer_anti F E (by omega)),
      hlevel (i+1) (by omega),hlevel i hi]
  have hpos : 0 < a := Nat.pos_of_ne_zero fun h => by
    rw [h,zero_mul] at hmul
    exact (Nat.card_pos (α:=G (f i))).ne hmul
  symm
  refine Subgroup.eq_of_le_of_card_ge
    (ramificationFiltration_antitone F E (NormChain.inverse_step F E f hp i hi)) ?_
  exact Nat.le_of_mul_le_mul_left
    (((Nat.mul_le_mul_right _ ha).trans hb).trans hmul.symm.le) hpos

lemma psi_strict (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel E] [FiniteDimensional F E] :
    StrictMono (psi (herbrandPhiHomeomorph F E)) := by
  intro x y h
  apply (herbrandPhi_strictMono F E).lt_iff_lt.mp
  exact (herbrandPhiHomeomorph_symm_apply F E x).trans_lt
    (h.trans_eq (herbrandPhiHomeomorph_symm_apply F E y).symm)

lemma upper_antitone_real : Antitone (fun y => R (Ψ y)) := by
  intro a b h
  have hm := (psi_strict F E).monotone h
  dsimp only [ramificationGroupAt]
  split
  · split
    · exact le_rfl
    · next h' => exact False.elim (h' (hm.trans (by assumption)))
  · split
    · exact le_top
    · exact ramificationFiltration_antitone F E (Int.ceil_le_ceil hm)

set_option maxHeartbeats 550000 in
lemma cyclic_interval [IsCyclic Gal(E/F)] (i : ℤ) (y : ℝ) (hy : y ∈ Ioc (i : ℝ) ((i : ℝ) + 1)) :
    R (Ψ y) = R (Ψ ((i:ℝ)+1)) := by
  have htop : Ψ (-1) = -1 := by
    apply (herbrandPhi_strictMono F E).injective
    exact (herbrandPhiHomeomorph_symm_apply F E _).trans (herbrandPhi_neg_one F E).symm
  by_cases hi : -1 ≤ i
  · refine le_antisymm ?_ (upper_antitone_real F E hy.2)
    have hrel := inverse_int_rel F E
    have he : Ψ (i:ℝ) = (p i:ℝ) := by
      rw [← hrel i hi,← herbrandPhiHomeomorph_apply,psi,Homeomorph.symm_apply_apply]
    have hl : (p i:ℝ) < Ψ y := he ▸ psi_strict F E hy.1
    have hx : -1 < Ψ y := by
      rw [← htop]
      exact psi_strict F E ((show (-1:ℝ) ≤ (i:ℝ) by exact_mod_cast hi).trans_lt hy.1)
    rw [show (i:ℝ)+1 = ((i+1:ℤ):ℝ) by push_cast; rfl,real_level F E _ hrel _ (by omega),← cyclic_no_drop F E i hi]
    unfold ramificationGroupAt
    rw [if_neg hx.not_ge]
    exact ramificationFiltration_antitone F E (Int.lt_iff_add_one_le.mp (Int.lt_ceil.mpr hl))
  · have he : (i:ℝ) + 1 ≤ -1 := by exact_mod_cast (show i + 1 ≤ -1 by omega)
    have ht : Ψ ((i:ℝ)+1) ≤ -1 := ((psi_strict F E).monotone he).trans_eq htop
    have ht' := ((psi_strict F E).monotone hy.2).trans ht
    simp only [ramificationGroupAt,if_pos ht,if_pos ht']

set_option maxHeartbeats 550000 in
/-- Equality can be tested on cyclic quotients. Complex characters separate
the points of every finite abelian quotient. -/
lemma upper_interval (i : ℤ) (y : ℝ) (hy : y ∈ Ioc (i : ℝ) ((i : ℝ) + 1)) :
    R (Ψ y) = R (Ψ ((i:ℝ)+1)) := by
  refine le_antisymm ?_ (upper_antitone_real F E hy.2)
  intro σ hσ
  letI : NeZero (Monoid.exponent Gal(E/F) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  apply (CommGroup.forall_monoidHom_apply_eq_one_iff ℂ _ σ).mp
  intro χ hχ
  let K := fixedField χ.ker
  obtain ⟨v,t,hK,hF⟩ := _root_.LocalField.NFArtin.extend F K
  letI : IsAbelianGalois F K := .of_algHom K.val
  letI : IsCyclic Gal(K/F) := cyclic_quotient F E χ
  have hk : R (Ψ ((i:ℝ)+1)) ≤ χ.ker :=
    fun x hx => MonoidHom.mem_ker.mpr (hχ x hx)
  have eq := (upper_ker F E χ.ker ((i:ℝ)+1)).mp hk
  have hh := (upper_ker F E χ.ker y).mpr ((cyclic_interval F K i y hy).trans eq)
  exact MonoidHom.mem_ker.mp (hh hσ)

set_option maxHeartbeats 550000 in
lemma no_drop_between (i : ℤ) (hi : -1 ≤ i) :
    V (p i + 1) = V (p (i+1)) := by
  letI : (v₀ F).HasExtension (v₀ E) := automatic
  have h := inverse_int_rel F E
  have hu := NormChain.inverse_step F E _ h i hi
  let m := p i + 1
  have hm : -1 ≤ m :=
    (norm_estimate_at_inverse i (p i) hi (h i hi)).1.trans (show p i ≤ p i + 1 by omega)
  have he : φ (m:ℝ) ∈ Ioc (i:ℝ) ((i:ℝ)+1) := by
    constructor
    · rw [← h i hi]
      exact herbrandPhi_strictMono F E (by exact_mod_cast (show p i < m by unfold m; omega))
    · rw [show (i:ℝ)+1 = ((i+1:ℤ):ℝ) by push_cast; rfl,← h (i+1) (by omega)]
      exact (herbrandPhi_strictMono F E).monotone (by exact_mod_cast hu)
  have hh := upper_interval F E i _ he
  rw [← herbrandPhiHomeomorph_apply,psi,Homeomorph.symm_apply_apply,
    NormTower.at_integer F E _ hm] at hh
  exact hh.trans (by rw [show (i:ℝ)+1 = ((i+1:ℤ):ℝ) by push_cast; rfl]
                     exact real_level F E _ h _ (by omega))

end

set_option maxHeartbeats 550000 in
/-- A continuous real function with locally constant left derivative is
differentiable on that neighbourhood, with the stated derivative. -/
lemma local_from_left {f : ℝ → ℝ} (hf : Continuous f) {a c : ℝ}
    (h : ∀ᶠ x in 𝓝 a, HasDerivWithinAt f c (Iic x) x) :
    HasDerivAt f c a := by
  obtain ⟨u,v,⟨hu,hv⟩,hm⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  let g := fun x : ℝ => f x - x*c
  let w := fun x : ℝ => g (-x)
  have hw : Continuous w := (hf.sub (continuous_id.mul continuous_const)).comp continuous_neg
  have hd (x : ℝ) (hx : x ∈ Ioo u v) : HasDerivWithinAt g 0 (Iic x) x := by
    simpa only [one_mul,sub_self] using!
      (show HasDerivWithinAt f c (Iic x) x from hm hx).sub
        ((hasDerivAt_id' x).mul_const c).hasDerivWithinAt
  have hc (x : ℝ) (hx : x ∈ Ioo u v) : g x = g a := by
    have h0 (y : ℝ) (hy : y ∈ Ico (min (-x) (-a)) (max (-x) (-a))) :
        HasDerivWithinAt w 0 (Ici y) y := by
      have hy' : -y ∈ Ioo u v := by
        rcases hx with ⟨hx1,hx2⟩
        rcases hy with ⟨hy1,hy2⟩
        rcases min_le_iff.mp hy1 with h1|h1 <;> rcases lt_max_iff.mp hy2 with h2|h2 <;>
          constructor <;> linarith
      have hm' : MapsTo (fun z : ℝ => -z) (Ici y) (Iic (-y)) :=
        fun _ h' => neg_le_neg (show y ≤ _ from h')
      simpa only [zero_mul] using! (hd _ hy').comp y (hasDerivAt_id' y).neg.hasDerivWithinAt hm'
    have hc' := constant_of_has_deriv_right_zero hw.continuousOn h0
    have he := (hc' (-x) ⟨min_le_left _ _,le_max_left _ _⟩).trans
      (hc' (-a) ⟨min_le_right _ _,le_max_right _ _⟩).symm
    simpa only [w,neg_neg] using he
  have hd' : HasDerivAt (fun x => g a + x*c) c a := by
    simpa only [one_mul] using ((hasDerivAt_id' a).mul_const c).const_add (g a)
  exact hd'.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hu hv)
    fun x hx => (sub_eq_iff_eq_add.mp (hc x hx)))

set_option maxHeartbeats 550000 in
open scoped Classical in
/-- Hasse–Arf in the original formulation about breaks of the inverse Herbrand function. -/
theorem hasseArf_inverseHerbrandHasBreak (b : ℝ)
    (hb : inverseHerbrandHasBreak Ψ b) : ∃ n : ℤ, b = (n : ℝ) := by
  by_contra! hn
  letI : (v₀ F).HasExtension (v₀ E) := automatic
  let i := ⌊b⌋
  let c := ramificationOrderRatio F E (Ψ b)
  have hc : c ≠ 0 := by
    apply div_ne_zero
    · exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    · exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hl : (i:ℝ) < b := lt_of_le_of_ne (Int.floor_le b) (hn i).symm
  have hr : b < (i:ℝ)+1 := Int.lt_floor_add_one b
  have hd : HasDerivAt φ c (Ψ b) := by
    apply local_from_left (herbrandPhiHomeomorph F E).continuous
    have hmem : ∀ᶠ x in 𝓝 (Ψ b), φ x ∈ Ioo (i:ℝ) ((i:ℝ)+1) := by
      exact (herbrandPhiHomeomorph F E).continuous.continuousAt.preimage_mem_nhds
        (show Ioo (i:ℝ) ((i:ℝ)+1) ∈ 𝓝 (herbrandPhiHomeomorph F E (Ψ b)) by
          rw [psi,Homeomorph.apply_symm_apply]
          exact Ioo_mem_nhds hl hr)
    filter_upwards [hmem] with x hx
    have he := (upper_interval F E i _ ⟨hx.1,hx.2.le⟩).trans
      (upper_interval F E i b ⟨hl,hr.le⟩).symm
    rw [← herbrandPhiHomeomorph_apply,psi,Homeomorph.symm_apply_apply] at he
    have hu : c = ramificationOrderRatio F E x := by
      unfold c ramificationOrderRatio
      rw [he]; rfl
    rw [hu]
    exact Restriction.left_derivative F E x
  have hd' : HasDerivAt Ψ c⁻¹ b :=
    HasDerivAt.of_local_left_inverse (psi (herbrandPhiHomeomorph F E)).continuous.continuousAt hd hc
      (Eventually.of_forall (herbrandPhiHomeomorph_symm_apply F E))
  exact hb (by rw [hd'.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _),
    hd'.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _),div_self (inv_ne_zero hc)])

open scoped Classical in
theorem hasseArf (b : ℝ)
    (hb : isUpperRamificationBreak R (fun x : ℝ ↦ Ψ x) b) :
    ∃ n : ℤ, b = (n : ℝ) := by
  by_contra! hn
  let i := ⌊b⌋
  have hl : (i:ℝ) < b := lt_of_le_of_ne (Int.floor_le b) (hn i).symm
  have hr : b < (i:ℝ)+1 := Int.lt_floor_add_one b
  obtain ⟨y,hy,h⟩ := hb ((i:ℝ)+1-b) (sub_pos.mpr hr)
  exact h.ne ((upper_interval F E i y ⟨hl.trans hy.1,by linarith [hy.2]⟩).trans
    (upper_interval F E i b ⟨hl,hr.le⟩).symm)

set_option maxHeartbeats 550000 in
/-- At an integral index in an abelian extension, the next integer detects a break. -/
theorem hasseArf_iff_lowerInteger (b : ℤ) :
    isUpperRamificationBreak R (fun x : ℝ ↦ Ψ x) (b : ℝ) ↔
      R (Ψ (b : ℝ)) ≠ R (Ψ ((b:ℝ)+1)) := by
  constructor
  · intro h
    obtain ⟨y,hy,hy'⟩ := h 1 one_pos
    exact ne_of_eq_of_ne (rfl) (hy'.ne.symm.trans_eq (upper_interval F E b y ⟨hy.1,hy.2.le⟩))
  intro h ε hε
  obtain ⟨y,h₁,h₂⟩ := exists_between (show (b:ℝ) < min ((b:ℝ)+1) ((b:ℝ)+ε) by
    exact lt_min (by linarith) (by linarith))
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  refine ⟨y,⟨h₁,h₄⟩,?_⟩
  change R (Ψ y) < R (Ψ (b:ℝ))
  rw [upper_interval F E b y ⟨h₁,h₃.le⟩]
  exact lt_of_le_of_ne (upper_antitone_real F E (by linarith)) h.symm

open scoped Classical in
/-- Element-level witness form of Hasse–Arf: an upper ramification break of an abelian extension of
local fields is an integer `n` and is witnessed by an element of `Gal(E/F)` lying in `V (ψ b)` but
not in `V (ψ (b + 1))`. -/
theorem exists_not_mem_hasseArf (b : ℝ)
    (hb : isUpperRamificationBreak R (fun x : ℝ ↦ Ψ x) b) :
    ∃ n : ℤ, b = (n : ℝ) ∧ ∃ σ : Gal(E/F), σ ∈ R (Ψ b) ∧ σ ∉ R (Ψ (b+1)) := by
  obtain ⟨n,rfl⟩ := hasseArf b hb
  refine ⟨n,rfl,?_⟩
  by_contra! h
  exact ((hasseArf_iff_lowerInteger n).mp hb)
    (le_antisymm (fun x hx => h x hx) (upper_antitone_real F E (by linarith)))

end NumberField.Ramification
