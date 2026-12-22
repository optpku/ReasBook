/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import DFPWolfe.AdaptivePolar.Asymptotics.Projection
public import DFPWolfe.AdaptivePolar.Asymptotics.Spectrum

/-!
# Quantitative bounds on the counterexample and its interpolation residuals
-/

@[expose] public section
noncomputable section

open Filter
open scoped Matrix Topology ContDiff

namespace DFPWolfe.AdaptivePolar

open DFP.Polar.General

namespace Projection

/-- Helper for eq:planar-distance. The distance formed directly from the
matrices and actual gradients of a classical DFP iteration at a positive
index, without passing to an auxiliary secant iteration. -/
def inverseQ {n : ℕ} (it : DFP.InverseIteration (Fin n)) (k : ℕ) : ℝ :=
  let g := DFP.gradients it.objective it.point
  Q (it.inverseHessian k) (g k).ofLp (g k - g (k - 1)).ofLp

/-- Helper for eq:planar-distance. The classical and secant formulations
of the minimum agree on all positive indices of a common trajectory. -/
theorem inverseQ_eq_orbitQ {it : DFP.InverseIteration (Fin 2)} {s : DFP.SecantIteration 2}
    (hf : s.objective = it.objective) (hx : s.point = it.point)
    (hH : s.inverseHessian = it.inverseHessian) {k : ℕ} (hk : 0 < k) :
    inverseQ it k = orbitQ s k := by
  simp only [inverseQ, orbitQ, gradAt, DFP.PlanarConvergence.SecantDegeneration.secant_def,
    hf, hx, hH, DFP.gradients_apply, Nat.sub_add_cancel hk]

end Projection

namespace Adaptive

/-- Helper for eq:general-radius-step-orders. If the critical power of a
nonnegative sequence has a positive harmonic leading term, its summable
powers are exactly the strictly larger powers. -/
private theorem powerCriterion {r : ℕ → ℝ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hr : ∀ j, 0 ≤ r j)
    (h : Tendsto (fun j : ℕ ↦ (j : ℝ) * r j ^ a) atTop (𝓝 c)) (d : ℝ) :
    Summable (fun j ↦ r j ^ d) ↔ a < d := by
  obtain ⟨he, _⟩ := harmonicTail hc h
  have hv : 0 ≤ (fun j : ℕ ↦ c / j) :=
    fun j ↦ div_nonneg hc.le (Nat.cast_nonneg j)
  have hp := he.rpow (r := d / a) hv
  rw [← Nat.cofinite_eq_atTop] at hp
  have h₁ : (fun j ↦ r j ^ a) ^ (d / a) = (fun j ↦ r j ^ d) := by
    funext j
    rw [Pi.pow_apply, ← Real.rpow_mul (hr j), mul_div_cancel₀ _ ha.ne']
  have h₂ : (fun j : ℕ ↦ c / j) ^ (d / a) =
      (fun j : ℕ ↦ c ^ (d / a) * ((j : ℝ) ^ (d / a))⁻¹) := by
    funext j
    rw [Pi.pow_apply, Real.div_rpow hc.le (Nat.cast_nonneg _), div_eq_mul_inv]
  rw [h₁, h₂] at hp
  rw [hp.summable_iff, summable_mul_left_iff (Real.rpow_pos_of_pos hc _).ne',
    Real.summable_nat_rpow_inv, one_lt_div ha]

/-- Helper for eq:general-radius-step-orders. The critical power of a chord
inherits the harmonic term of the amplitude, multiplied by the corresponding
power of the limiting turn coefficient. -/
private theorem chordIndexLimit {r s : ℕ → ℝ} {a c e : ℝ}
    (hs : ∀ j, 0 < s j) (hr : ∀ j, 0 ≤ r j) (he : 0 < e)
    (h : Tendsto (fun j : ℕ ↦ (j : ℝ) * s j ^ a) atTop (𝓝 c))
    (ht : Tendsto (fun j ↦ r j / s j) atTop (𝓝 e)) :
    Tendsto (fun j : ℕ ↦ (j : ℝ) * r j ^ a) atTop (𝓝 (c * e ^ a)) := by
  apply (h.mul (ht.rpow_const (.inl he.ne'))).congr'
  filter_upwards with j
  rw [Real.div_rpow (hr j) (hs j).le, mul_assoc, mul_div_cancel₀ _
    (Real.rpow_pos_of_pos (hs j) a).ne']

/-- Helper for eq:planar-ratio. The quotient of two sequences of harmonic
order tends to the quotient of their leading constants. -/
private theorem harmonicQuotient {f g : ℕ → ℝ} {a c : ℝ} (hc : c ≠ 0)
    (hf : Tendsto (fun j : ℕ ↦ (j : ℝ) * f j) atTop (𝓝 a))
    (hg : Tendsto (fun j : ℕ ↦ (j : ℝ) * g j) atTop (𝓝 c)) :
    Tendsto (fun j ↦ f j / g j) atTop (𝓝 (a / c)) := by
  refine (hf.div hg hc).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hj.ne')

/-- Helper for eq:general-radius-step-orders. The coefficient of the
harmonic term in the critical power of a chord with limiting turn `a`. -/
def chordConstant (p : Reference) (β a : ℝ) : ℝ :=
  ((1 + β) * (p.drift p.center / p.γ))⁻¹ * a ^ (1 + β)

/-- Helper for eq:general-radius-step-orders. A positive limiting turn
gives a strictly positive harmonic coefficient. -/
theorem chordConstant_pos (p : Reference) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    0 < chordConstant p β a :=
  mul_pos (inv_pos.mpr (mul_pos (add_pos zero_lt_one hβ) (div_pos p.drift_pos p.gamma_pos)))
    (Real.rpow_pos_of_pos ha _)

/-- Helper for thm:main. Quantitative asymptotics of the actual classical
iteration, including the comparison following thm:planar-convergence. -/
structure OrbitLimits (p : Reference) (β τ : ℝ) (it : DFP.InverseIteration (Fin 2)) : Prop where
  /-- Helper for lem:fixed-geometry. Even line search coefficients have a positive limit. -/
  even : Tendsto (fun j ↦ it.stepLength (2 * j)) atTop (𝓝 (p.firstTurn p.center / p.e))
  /-- Helper for lem:fixed-geometry. Odd line search coefficients have a positive limit. -/
  odd : Tendsto (fun j ↦ it.stepLength (2 * j + 1)) atTop (𝓝 (p.secondTurn / p.o))
  /-- Helper for eq:general-radius-step-orders. Critical powers of even displacements. -/
  evenChord : Tendsto (fun j : ℕ ↦ (j : ℝ) *
    ‖it.point (2 * j + 1) - it.point (2 * j)‖ ^ (1 + β))
      atTop (𝓝 (chordConstant p β (p.firstTurn p.center)))
  /-- Helper for eq:general-radius-step-orders. Critical powers of odd displacements. -/
  oddChord : Tendsto (fun j : ℕ ↦ (j : ℝ) *
    ‖it.point (2 * j + 1 + 1) - it.point (2 * j + 1)‖ ^ (1 + β))
      atTop (𝓝 (chordConstant p β p.secondTurn))
  /-- Helper for lem:fixed-geometry. The largest inverse eigenvalue tends to one. -/
  largest : Tendsto (fun k ↦ (it.inverseHessianPosDef k).isHermitian.eigenvalues₀ 0) atTop (𝓝 1)
  /-- Helper for lem:fixed-geometry. The least eigenvalue is quadratic in the cycle scale. -/
  smallest : Asymptotics.IsEquivalent atTop
    (fun k ↦ (it.inverseHessianPosDef k).isHermitian.eigenvalues₀ 1)
    (fun k ↦ b p β τ k ^ 2 / p.γ)
  /-- Helper for eq:planar-distance. Squared projection distances at the even points vanish. -/
  projection : Tendsto (fun j ↦ Projection.inverseQ it (2 * j)) atTop (𝓝 0)
  /-- Helper for eq:planar-ratio. The scaled drops have an exact positive limit. -/
  relative : Tendsto (fun j : ℕ ↦ (j : ℝ) *
    (1 - Projection.inverseQ it (2 * (j + 1)) / Projection.inverseQ it (2 * j)))
      atTop (𝓝 (2 / (1 + β)))
  /-- Helper for eq:planar-ratio. Relative decreases are not summable. -/
  divergence : ¬ Summable (fun j ↦
    1 - Projection.inverseQ it (2 * (j + 1)) / Projection.inverseQ it (2 * j))

variable {p : Reference} {a₀ A₀ c₁ c₂ β τ κ σ : ℝ}
  {w : DFP.StrongWolfeCounterexample (Fin 2) (1 / 2) (3 / 2) c₁ c₂}

/-- Helper for eq:general-radius-step-orders. On the realized classical
DFP iteration the powers of the displacement lengths are summable precisely
above the Hölder threshold `1 + β`. -/
theorem OrbitLimits.summable_chords_iff {it : DFP.InverseIteration (Fin 2)}
    (h : OrbitLimits p β τ it) (hβ : 0 < β) (d : ℝ) :
    Summable (fun k ↦ ‖it.point (k + 1) - it.point k‖ ^ d) ↔ 1 + β < d := by
  have he := powerCriterion (add_pos zero_lt_one hβ)
    (chordConstant_pos p hβ p.firstTurn_pos) (fun _ ↦ norm_nonneg _) h.evenChord d
  have ho := powerCriterion (add_pos zero_lt_one hβ)
    (chordConstant_pos p hβ p.return_pos) (fun _ ↦ norm_nonneg _) h.oddChord d
  constructor
  · intro hs
    have hi : Function.Injective (fun j : ℕ ↦ 2 * j) :=
      fun _ _ h' ↦ Nat.mul_left_cancel Nat.zero_lt_two h'
    exact he.mp (hs.comp_injective hi)
  · intro hd
    exact Summable.even_add_odd (he.mpr hd) (ho.mpr hd)

/-- Helper for eq:planar-ratio. The projection error over one cycle attains
the critical Hölder order in the two actual displacement lengths, with a
strictly positive limiting quotient. -/
theorem OrbitLimits.criticalDrop {it : DFP.InverseIteration (Fin 2)}
    (h : OrbitLimits p β τ it) (hβ : 0 < β) :
    let C := 2 / (1 + β) /
      (chordConstant p β (p.firstTurn p.center) + chordConstant p β p.secondTurn)
    0 < C ∧ Tendsto (fun j : ℕ ↦
      (1 - Projection.inverseQ it (2 * (j + 1)) / Projection.inverseQ it (2 * j)) /
        (‖it.point (2 * j + 1) - it.point (2 * j)‖ ^ (1 + β) +
          ‖it.point (2 * j + 1 + 1) - it.point (2 * j + 1)‖ ^ (1 + β))) atTop (𝓝 C) := by
  have hc := add_pos (chordConstant_pos p hβ p.firstTurn_pos)
    (chordConstant_pos p hβ p.return_pos)
  refine ⟨div_pos (div_pos zero_lt_two (add_pos zero_lt_one hβ)) hc, ?_⟩
  apply harmonicQuotient hc.ne' h.relative
  simp only [mul_add]
  exact h.evenChord.add h.oddChord

/-- Helper for eq:planar-distance. The prescribed gradients and matrices
give exactly the projection distances of the realized objective. -/
theorem Source.inverseQ_eq (hw : Source p β τ σ w) (j : ℕ) :
    Projection.inverseQ w.iteration (2 * j) = evenDistance p β τ j := by
  simp only [Projection.inverseQ, hw.gradients_eq, hw.inverseHessian_eq, evenDistance]

/-- Helper for thm:main. The matrix and projection limits hold on the same
DFP certificate for every sufficiently small admissible starting scale. -/
theorem orbitLimits (p : Reference) (hβ : 0 < β) (hβ' : β < 1)
    (ha : 0 < a₀) (hA : 0 < A₀) :
    ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε → ∀ {c₁ c₂ κ σ : ℝ},
      Data p a₀ A₀ c₁ c₂ β τ κ →
      ∀ {w : DFP.StrongWolfeCounterexample (Fin 2) (1 / 2) (3 / 2) c₁ c₂},
        Source p β τ σ w → OrbitLimits p β τ w.iteration := by
  obtain ⟨ε, hε, hq⟩ := projectionAsymptotics p hβ hβ' ha hA
  obtain ⟨_, _, _, _, _, _, δ, hδ, ht⟩ := p.existsTube hβ hβ'
  obtain ⟨r, hr, hs⟩ := p.scaleAsymptotics hβ hβ'
  refine ⟨min ε (min δ r), lt_min hε (lt_min hδ hr), ?_⟩
  intro τ hτ hl c₁ c₂ κ σ d w hw
  obtain ⟨he, hδ', hr'⟩ := (lt_min_iff.mp hl).imp_right lt_min_iff.mp
  have hscale := (hs τ hτ hr').2.2
  have tube := ht τ hτ hδ'
  obtain ⟨hE, hO⟩ := d.bothPhases hβ tube
  obtain ⟨_, _, hM, hm, _⟩ := d.spectralLimits hβ tube
  obtain ⟨hv, hlim, _, hn⟩ := hq τ hτ he d
  have hspec (k : ℕ) : (w.iteration.inverseHessianPosDef k).isHermitian.eigenvalues₀ =
      (d.positiveDefinite k).isHermitian.eigenvalues₀ :=
    DFP.SecantIteration.orderedEigenvaluesCongr _ _ (congrFun hw.inverseHessian_eq k)
  constructor
  · rw [hw.stepLength_eq]
    exact hE.length
  · rw [hw.stepLength_eq]
    exact hO.length
  · rw [hw.point_eq]
    apply chordIndexLimit tube.pos (fun _ ↦ norm_nonneg _) p.firstTurn_pos hscale
    simpa only [b, Nat.mul_div_cancel_left _ Nat.zero_lt_two] using hE.chord
  · rw [hw.point_eq]
    have hi (j : ℕ) : (2 * j + 1) / 2 = j := by omega
    apply chordIndexLimit tube.pos (fun _ ↦ norm_nonneg _) p.return_pos hscale
    simpa only [b, hi, Reference.secondTurn] using hO.chord
  · simpa only [hspec] using hM
  · simpa only [hspec] using hm
  · simpa only [hw.inverseQ_eq] using hv
  · simpa only [hw.inverseQ_eq] using hlim
  · simpa only [hw.inverseQ_eq] using hn

end Adaptive

namespace GeneralWolfe

/-- Helper for thm:main. Every permitted Wolfe pair and Hölder exponent
has a sharp planar counterexample realizing all the step, eigenvalue and
projection asymptotics simultaneously. -/
theorem quantitativeCertificate {c₁ c₂ ε β : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (hε : 0 < ε) (hβ : β ∈ Set.Ioo 0 1) :
    let p := parameters c₁ c₂ hc₁ hc₁₂ hc₂
    ∃ τ > 0, ∃ σ > 0,
      ∃ w : DFP.StrongWolfeCounterexample (Fin 2) (1 / 2) (3 / 2) c₁ c₂,
        Adaptive.Source p β τ σ w ∧ Transport.CounterexampleProperties β ε w LinearIsometry.id ∧
          Adaptive.OrbitLimits p β τ w.iteration := by
  intro p
  obtain ⟨a, ha, A, hA, κ, hκ, hwidth⟩ := planarCertificates hc₁ hc₁₂ hc₂ hε hβ
  obtain ⟨δ, hδ, hlim⟩ := Adaptive.orbitLimits p hβ.1 hβ.2 ha hA
  have hfour : (0 : ℝ) < 4 := by norm_num
  obtain ⟨σ, hσ, hσκ⟩ := exists_between (div_pos hκ hfour)
  obtain ⟨t, ht, hsmall⟩ := hwidth σ hσ hσκ
  obtain ⟨τ, hτ, h⟩ := exists_between (lt_min ht hδ)
  obtain ⟨ht', hδ'⟩ := lt_min_iff.mp h
  obtain ⟨d, w, hw, hc⟩ := hsmall τ hτ ht'
  exact ⟨τ, hτ, σ, hσ, w, hw, hc, hlim τ hτ hδ' d hw⟩

end GeneralWolfe

namespace Reference

/-- Helper for eq:general-radius-step-orders. On one cycle the power
`s^(1-β)` loses an amount comparable to `s²` when the relative scale
decrease is comparable to `s^(1+β)`. -/
private theorem powerDrop {β s u d D : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (hs : 0 < s) (hu : 0 < u) (hle : u ≤ s)
    (hl : d * s ^ (1 + β) ≤ 1 - u / s)
    (hh : 1 - u / s ≤ D * s ^ (1 + β)) :
    (1 - β) * d * s ^ 2 ≤ s ^ (1 - β) - u ^ (1 - β) ∧
      s ^ (1 - β) - u ^ (1 - β) ≤ D * s ^ 2 := by
  have he := sub_pos.mpr hβ'
  have he' : 1 - β ≤ 1 := sub_le_self _ hβ.le
  have hr := div_pos hu hs
  have hr' := (div_le_one hs).mpr hle
  have hs' := Real.rpow_pos_of_pos hs (1 - β)
  have hpow : s ^ (1 + β) * s ^ (1 - β) = s ^ 2 := by
    have hsum : 1 + β + (1 - β) = 2 := by ring
    rw [← Real.rpow_add hs, hsum, Real.rpow_two]
  have hsub : s ^ (1 - β) - u ^ (1 - β) = (1 - (u / s) ^ (1 - β)) * s ^ (1 - β) := by
    rw [Real.div_rpow hu.le hs.le, sub_mul, one_mul, div_mul_cancel₀ _ hs'.ne']
  rw [hsub, ← hpow, ← mul_assoc, ← mul_assoc D]
  constructor
  · apply mul_le_mul_of_nonneg_right _ hs'.le
    have hz : -1 ≤ u / s - 1 := by linarith only [hr]
    have h := rpow_one_add_le_one_add_mul_self hz he.le he'
    rw [add_sub_cancel] at h
    linarith only [h, mul_le_mul_of_nonneg_left hl he.le]
  · have h : u / s ≤ (u / s) ^ (1 - β) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr' he'
    exact mul_le_mul_of_nonneg_right ((sub_le_sub_left h 1).trans hh) hs'.le

/-- Helper for eq:general-radius-step-orders. The adaptive power losses
are uniformly comparable to the squared cycle scales. -/
theorem powerDropBounds (p : Reference) {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ d > 0, ∃ D > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε → ∀ j,
      let s := (p.orbit β τ j).1
      let u := (p.orbit β τ (j + 1)).1
      d * s ^ 2 ≤ s ^ (1 - β) - u ^ (1 - β) ∧
        s ^ (1 - β) - u ^ (1 - β) ≤ D * s ^ 2 := by
  let d := p.drift p.center / p.γ
  have hd : 0 < d := div_pos p.drift_pos p.gamma_pos
  obtain ⟨C, _, ε, hε, hscale⟩ := p.scaleExpansion hβ hβ'
  obtain ⟨δ, hδ, hsmall⟩ := smallQuadratic hβ' (half_pos hd) C
  obtain ⟨_, _, _, _, _, _, r, hr, ht⟩ := p.existsTube hβ hβ'
  refine ⟨_, mul_pos (sub_pos.mpr hβ') (half_pos hd), _, add_pos hd (half_pos hd),
    min ε (min δ r), lt_min hε (lt_min hδ hr), ?_⟩
  intro τ hτ hs j s u
  obtain ⟨he, hδ', hr'⟩ := (lt_min_iff.mp hs).imp_right lt_min_iff.mp
  have tube := ht τ hτ hr'
  have hp : 0 < s := tube.pos j
  have hle : s ≤ τ := tube.decreasing.antitone (Nat.zero_le j)
  have h := abs_le.mp ((hscale τ hτ he j).trans (hsmall s hp (hle.trans_lt hδ')))
  apply powerDrop hβ hβ' hp (tube.pos (j + 1)) (tube.decreasing.antitone (Nat.le_succ j))
  · linarith only [h.2]
  · linarith only [h.1]

end Reference

namespace Adaptive

open Reference

variable {p : Reference} {a₀ A₀ c₁ c₂ β τ κ : ℝ}

/-- Helper for eq:general-radius-step-orders. The nonnegative successive
decreases of a sequence tending to `c` have tail sums exactly `f k - c`. -/
private theorem dropSum {f : ℕ → ℝ} {c : ℝ} (h : Tendsto f atTop (𝓝 c))
    (hm : ∀ k, 0 ≤ f k - f (k + 1)) (k : ℕ) :
    HasSum (fun j ↦ f (k + j) - f (k + j + 1)) (f k - c) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ hm _) _).mpr
  have hshift : Tendsto (fun j ↦ f (k + j)) atTop (𝓝 c) := by
    simpa only [add_comm k] using (tendsto_add_atTop_iff_nat k).mpr h
  have ht := hshift.const_sub (f k)
  apply ht.congr'
  filter_upwards with n
  simpa only [Nat.add_zero, ← Nat.add_assoc] using
    (Finset.sum_range_sub' (fun j ↦ f (k + j)) n).symm

/-- Helper for eq:general-radius-step-orders. Summing inequalities for
the adjacent losses compares an infinite tail with a single endpoint. -/
private theorem tailComparison {f w : ℕ → ℝ} {c d D : ℝ} (hd : 0 < d)
    (hf : Tendsto f atTop (𝓝 c)) (hw : ∀ k, 0 ≤ w k)
    (h : ∀ k, d * w k ≤ f k - f (k + 1) ∧ f k - f (k + 1) ≤ D * w k) (k : ℕ) :
    Summable (fun j ↦ w (k + j)) ∧
      d * (∑' j, w (k + j)) ≤ f k - c ∧ f k - c ≤ D * (∑' j, w (k + j)) := by
  have hsum := dropSum hf (fun j ↦ (mul_nonneg hd.le (hw j)).trans (h j).1) k
  have hlo := Summable.of_nonneg_of_le (fun j ↦ mul_nonneg hd.le (hw (k + j)))
    (fun j ↦ (h (k + j)).1) hsum.summable
  have hs := (summable_mul_left_iff hd.ne').mp hlo
  have hh := hs.mul_left D
  have hl := hlo.tsum_le_tsum (fun j ↦ (h (k + j)).1) hsum.summable
  have hu := hsum.summable.tsum_le_tsum (fun j ↦ (h (k + j)).2) hh
  rw [hsum.tsum_eq, tsum_mul_left] at hl hu
  exact ⟨hs, hl, hu⟩

/-- Helper for eq:general-radius-step-orders. A sum of two consecutive
scale powers drops by one cycle loss at every physical index. This
telescopes across both parities, without changing the tail index. -/
private theorem pairedLoss {d D : ℝ}
    (h : ∀ j, let s := (p.orbit β τ j).1
              let u := (p.orbit β τ (j + 1)).1
              d * s ^ 2 ≤ s ^ (1 - β) - u ^ (1 - β) ∧
                s ^ (1 - β) - u ^ (1 - β) ≤ D * s ^ 2) (k : ℕ) :
    let f := fun i ↦ b p β τ i ^ (1 - β) + b p β τ (i + 1) ^ (1 - β)
    d * b p β τ k ^ 2 ≤ f k - f (k + 1) ∧
      f k - f (k + 1) ≤ D * b p β τ k ^ 2 := by
  have hi : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
  have he (x y z : ℝ) : x + y - (y + z) = x - z := by ring
  simp only [b, he, hi]
  exact h (k / 2)

/-- Helper for eq:general-radius-step-orders. The squared-scale tail is
comparable to `bₖ^(1-β)`, and in particular is summable. Both constants
work for any sufficiently small starting scale and every physical index. -/
theorem squareTailBounds (p : Reference) (hβ : 0 < β) (hβ' : β < 1) :
    ∃ d > 0, ∃ D > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε → ∀ k,
      let S := ∑' j, b p β τ (k + j) ^ 2
      Summable (fun j ↦ b p β τ (k + j) ^ 2) ∧
        d * b p β τ k ^ (1 - β) ≤ S ∧ S ≤ D * b p β τ k ^ (1 - β) := by
  obtain ⟨d, hd, D, hD, ε, hε, hdrop⟩ := p.powerDropBounds hβ hβ'
  obtain ⟨_, _, _, _, _, _, r, hr, ht⟩ := p.existsTube hβ hβ'
  refine ⟨_, one_div_pos.mpr hD, _, div_pos zero_lt_two hd, min ε r, lt_min hε hr, ?_⟩
  intro τ hτ hs k S
  obtain ⟨he, hr'⟩ := lt_min_iff.mp hs
  have tube := ht τ hτ hr'
  have he₀ := sub_pos.mpr hβ'
  have hb : Tendsto (b p β τ) atTop (𝓝 0) :=
    tube.limit.comp DFP.Polar.AngularGeometry.halfIndex_tendsto
  have hlim := hb.rpow_const_nhds_zero he₀
  have hsum := hlim.add ((tendsto_add_atTop_iff_nat 1).mpr hlim)
  rw [add_zero] at hsum
  obtain ⟨hw, hl, hu⟩ := tailComparison hd hsum (fun j ↦ sq_nonneg (b p β τ j))
    (pairedLoss (hdrop τ hτ he)) k
  simp only [sub_zero] at hl hu
  have hp : 0 < b p β τ (k + 1) := tube.pos _
  have hle : b p β τ (k + 1) ≤ b p β τ k :=
    tube.decreasing.antitone (Nat.div_le_div_right (Nat.le_succ k))
  refine ⟨hw, ?_, ?_⟩
  · rw [one_div, inv_mul_eq_div, div_le_iff₀' hD]
    exact (le_add_of_nonneg_right (Real.rpow_nonneg hp.le _)).trans hu
  · rw [div_mul_eq_mul_div, le_div_iff₀' hd, two_mul]
    exact hl.trans (add_le_add le_rfl (Real.rpow_le_rpow hp.le hle he₀.le))

/-- Helper for eq:general-radius-step-orders. The excess above radius
one is bounded above and below by multiples of the squared-scale tail.
The constants are the same ones as for the single step bounds. -/
theorem Data.radiusTail (d : Data p a₀ A₀ c₁ c₂ β τ κ) (ha : 0 < a₀) (k : ℕ) :
    let S := ∑' j, b p β τ (k + j) ^ 2
    Summable (fun j ↦ b p β τ (k + j) ^ 2) ∧
      S / a₀ ≤ radius p β τ k - 1 ∧ radius p β τ k - 1 ≤ 2 * A₀ * S := by
  have h (i : ℕ) : 1 / a₀ * b p β τ i ^ 2 ≤ radius p β τ i - radius p β τ (i + 1) ∧
      radius p β τ i - radius p β τ (i + 1) ≤ 2 * A₀ * b p β τ i ^ 2 := by
    rw [one_div, inv_mul_eq_div]
    exact d.radiusDrop ha i
  simpa only [one_div, inv_mul_eq_div] using tailComparison (one_div_pos.mpr ha)
    d.radialLimit (fun i ↦ sq_nonneg (b p β τ i)) h k

/-- Helper for eq:general-radius-step-orders. Radii approach the circle at
the rate `bₖ^(1-β)` uniformly over all sufficiently small starting scales. -/
theorem radiusOrder (p : Reference) (hβ : 0 < β) (hβ' : β < 1)
    (ha : 0 < a₀) (hA : 0 < A₀) :
    ∃ l > 0, ∃ L > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε →
      ∀ {c₁ c₂ κ : ℝ}, Data p a₀ A₀ c₁ c₂ β τ κ → ∀ k,
        l * b p β τ k ^ (1 - β) ≤ radius p β τ k - 1 ∧
        radius p β τ k - 1 ≤ L * b p β τ k ^ (1 - β) := by
  obtain ⟨c, hc, C, hC, ε, hε, h⟩ := squareTailBounds p hβ hβ'
  have hp := mul_pos zero_lt_two hA
  refine ⟨_, div_pos hc ha, _, mul_pos hp hC, ε, hε, ?_⟩
  intro τ hτ hs c₁ c₂ κ d k
  obtain ⟨_, hl, hu⟩ := h τ hτ hs k
  obtain ⟨_, hl', hu'⟩ := d.radiusTail ha k
  rw [div_mul_eq_mul_div, mul_assoc (2 * A₀)]
  exact ⟨(div_le_div_of_nonneg_right hl ha.le).trans hl', hu'.trans (mul_le_mul_of_nonneg_left hu hp.le)⟩

end Adaptive

namespace Adaptive

open Reference

variable {p : Reference} {a₀ A₀ c₁ c₂ β τ κ : ℝ}

/-- Helper for eq:fixed-support. The affine correction at the center of
one interpolation ball. -/
def correction (p : Reference) (β τ : ℝ) (k : ℕ) :=
  (multiplier p β τ k - 1) • point p β τ k

/-- Helper for eq:fixed-support. The even affine correction vanishes. -/
theorem correction_even (p : Reference) (β τ : ℝ) (j : ℕ) :
    correction p β τ (2 * j) = 0 := by
  rw [correction, multiplier, DFP.twoStepSequence_even, sub_self, zero_smul]

/-- Helper for eq:fixed-support. The odd affine correction has the same
leading term as the current amplitude, with coefficient one. -/
theorem Data.correctionLimit (d : Data p a₀ A₀ c₁ c₂ β τ κ) (hβ : 0 < β) :
    Tendsto (fun j ↦ ‖correction p β τ (2 * j + 1)‖ / (p.orbit β τ j).1 ^ (1 + β))
      atTop (𝓝 1) := by
  let t := fun j ↦ (p.orbit β τ j).1 ^ (1 + β)
  have hs : Tendsto (fun j ↦ (p.orbit β τ j).1) atTop (𝓝 0) := by
    have hi (j : ℕ) : (2 * j + 1) / 2 = j := by omega
    simpa only [Function.comp_def, b, hi] using d.limit.comp oddIndexLimit
  have hp (j) : 0 < t j := by
    have h := d.positive (2 * j)
    rw [b, Nat.mul_div_cancel_left _ Nat.zero_lt_two] at h
    exact Real.rpow_pos_of_pos h _
  have ht : Tendsto t atTop (𝓝 0) := hs.rpow_const_nhds_zero (add_pos zero_lt_one hβ)
  have hn : Tendsto (fun j ↦ -t j) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hneg := ht.neg
    rw [neg_zero] at hneg
    exact ⟨hneg, Eventually.of_forall fun j ↦ neg_ne_zero.mpr (hp j).ne'⟩
  have hr := ((Real.hasDerivAt_exp 0).tendsto_slope_zero.comp hn).abs
  have h := hr.mul (d.radialLimit.comp oddIndexLimit)
  rw [Real.exp_zero, abs_one, one_mul] at h
  apply h.congr'
  filter_upwards with j
  rw [correction, norm_smul, Real.norm_eq_abs, point, Geometry.point_norm _ (zero_lt_one.trans (d.outside _)).le, multiplier, DFP.twoStepSequence_odd]
  simp only [Function.comp_apply, smul_eq_mul, zero_add, abs_mul, abs_inv,
    abs_neg, abs_of_pos (hp j), mul_assoc]
  rw [← div_eq_inv_mul]

/-- Helper for eq:counterexample-nonlipschitz. On an even chord the
secant residual is exactly the next affine correction, for any objective
with the prescribed first and second derivatives at the centers. -/
theorem residual_eq_correction {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ∀ k, gradient f (point p β τ k) = gradients p β τ k)
    (hh : ∀ k, hessian f (point p β τ k) = 1) (j : ℕ) :
    let x := point p β τ
    gradient f (x (2 * j + 1)) - gradient f (x (2 * j)) -
      hessian f (x (2 * j)) (x (2 * j + 1) - x (2 * j)) =
        correction p β τ (2 * j + 1) := by
  simp only [hg, hh, one_apply_eq_self, correction, gradients, multiplier, DFP.twoStepSequence_even,
    sub_smul, one_smul, sub_sub_sub_cancel_right]

/-- Helper for eq:counterexample-nonlipschitz. The normalized residual
quotient has leading constant `δ_E^(-(1+α))` at the exact power
`τⱼ^(β-α)`, for any tested exponent `α`. -/
theorem Data.residualRatioLimit (d : Data p a₀ A₀ c₁ c₂ β τ κ)
    {B l L : ℝ} (hβ : 0 < β) (ht : p.Tube β τ B l L)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ∀ k, gradient f (point p β τ k) = gradients p β τ k)
    (hh : ∀ k, hessian f (point p β τ k) = 1) (α : ℝ) :
    let x := point p β τ
    Tendsto (fun j : ℕ ↦
      (‖gradient f (x (2 * j + 1)) - gradient f (x (2 * j)) -
          hessian f (x (2 * j)) (x (2 * j + 1) - x (2 * j))‖ /
        ‖x (2 * j + 1) - x (2 * j)‖ ^ (1 + α)) / (p.orbit β τ j).1 ^ (β - α))
      atTop (𝓝 (1 / p.firstTurn p.center ^ (1 + α))) := by
  have hlen := (d.bothPhases hβ ht).1.chord
  have hp := p.firstTurn_pos
  have hpow := hlen.rpow_const (p := 1 + α) (Or.inl hp.ne')
  have h := (d.correctionLimit hβ).div hpow (Real.rpow_pos_of_pos hp _).ne'
  apply h.congr'
  filter_upwards with j
  have he : β - α = (1 + β) - (1 + α) := by ring
  rw [Pi.div_apply, residual_eq_correction hg hh j, b, Nat.mul_div_cancel_left _ Nat.zero_lt_two,
    Real.div_rpow (norm_nonneg _) (ht.pos j).le, he, Real.rpow_sub (ht.pos j)]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

end Adaptive

end DFPWolfe.AdaptivePolar
