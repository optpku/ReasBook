/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Order.Bounds.Basic
import SunYuanOptimizationTheoryMethods.Chapter08.Lemma_8_2_6
import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_2_1

noncomputable section

namespace QuadraticProgram

variable {n me mi : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "EqMultiplier" => EuclideanSpace ℝ (Fin me)
local notation "IneqMultiplier" => EuclideanSpace ℝ (Fin mi)
local notation "AugPoint" => EuclideanSpace ℝ (Fin (n + 1))

/-- Helper for Chapter09 Theorem 9.2.2: package an `n`-vector and one extra coordinate as a point
of `ℝ^(n+1)`. -/
abbrev augmentRaw (x : Fin n → ℝ) (t : ℝ) : AugPoint :=
  WithLp.toLp 2 (Fin.snoc x t)

/-- Helper for Chapter09 Theorem 9.2.2: the augmented last-coordinate basis vector in `ℝ^(n+1)`
used to encode the strict inequality `x_(n+1) < 0`. -/
def lastCoordVector : AugPoint :=
  augmentRaw (n := n) 0 1

/-- Helper for Chapter09 Theorem 9.2.2: the source augmented objective `x̃ ↦ x̃_(n+1)`,
written as an inner product with the last-coordinate basis vector. -/
def lastCoordObj : AugPoint → ℝ :=
  fun z ↦ inner ℝ (lastCoordVector (n := n)) z

/-- Helper for Chapter09 Theorem 9.2.2: the augmented row normal `(aᵢ, bᵢ)` attached to the
`i`-th equality or inequality constraint of `P`. -/
def augmentedConstraintNormal (P : QuadraticProgram n me mi) (i : Fin (me + mi)) : AugPoint :=
  match finSumFinEquiv.symm i with
  | Sum.inl j => augmentRaw (n := n) (P.Aeq j) (P.beq j)
  | Sum.inr j => augmentRaw (n := n) (P.Aineq j) (P.bineq j)

/-- Helper for Chapter09 Theorem 9.2.2: the equality block inside `Fin (me + mi)` is the range
of `Fin.castAdd mi`. -/
def eqBlock (P : QuadraticProgram n me mi) : Set (Fin (me + mi)) :=
  Set.range (Fin.castAdd mi)

/-- Helper for Chapter09 Theorem 9.2.2: the inequality block inside `Fin (me + mi)` is the range
of `Fin.natAdd me`. -/
def ineqBlock (P : QuadraticProgram n me mi) : Set (Fin (me + mi)) :=
  Set.range (Fin.natAdd me)

/-- Helper for Chapter09 Theorem 9.2.2: the augmented descent-and-constraint system whose
nonemptiness is equivalent to primal feasibility. -/
def augmentedConstraintSystem (P : QuadraticProgram n me mi) : Set AugPoint :=
  descentDirections (lastCoordObj (n := n)) 0 ∩
    {d |
      (∀ i ∈ P.eqBlock,
        inner ℝ d (P.augmentedConstraintNormal i) = 0) ∧
      ∀ i ∈ P.ineqBlock,
        0 ≤ inner ℝ d (P.augmentedConstraintNormal i)}

/-- Helper for Chapter09 Theorem 9.2.2: the explicit dual-feasible ray built from the
Farkas-certificate multipliers. -/
def dualRay (P : QuadraticProgram n me mi) (lamEq : EqMultiplier) (lamIneq : IneqMultiplier)
    (t : ℝ) : DualVariable P where
  eqMultiplier := t • lamEq
  ineqMultiplier := t • lamIneq
  y := -P.g

/-- Helper for Chapter09 Theorem 9.2.2: evaluating the inner product of two augmented vectors
splits into the old coordinates plus the last-coordinate contribution. -/
lemma inner_augmentRaw_augmentRaw (x a : Fin n → ℝ) (s t : ℝ) :
    inner ℝ (augmentRaw (n := n) x s) (augmentRaw (n := n) a t) = dotProduct x a + s * t := by
  -- Expand the augmented inner product once and let the `Fin.snoc` coordinate formulas separate
  -- the last coordinate from the first `n` coordinates.
  rw [QuadraticProgram.augmentRaw, QuadraticProgram.augmentRaw, EuclideanSpace.inner_toLp_toLp,
    dotProduct_comm]
  rw [dotProduct, dotProduct, Fin.sum_univ_castSucc]
  -- After the split, `Fin.snoc` turns the zero coordinate into the scalar term and the successor
  -- coordinates into the original dot product.
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Helper for Chapter09 Theorem 9.2.2: every augmented point decomposes into its first `n`
coordinates and its last coordinate. -/
lemma augPoint_eq_augmentRaw (d : AugPoint) :
    d = augmentRaw (n := n) (Fin.init d.ofLp) (d (Fin.last n)) := by
  -- Compare coordinates and use `Fin.lastCases` to separate the last coordinate from the head.
  ext i
  cases i using Fin.lastCases with
  | last =>
      simp [QuadraticProgram.augmentRaw]
  | cast j =>
      simp [QuadraticProgram.augmentRaw, Fin.init]

@[simp] lemma augmentedConstraintNormal_castAdd
    (P : QuadraticProgram n me mi) (i : Fin me) :
    P.augmentedConstraintNormal (Fin.castAdd mi i) = augmentRaw (n := n) (P.Aeq i) (P.beq i) := by
  simp [QuadraticProgram.augmentedConstraintNormal]

@[simp] lemma augmentedConstraintNormal_natAdd
    (P : QuadraticProgram n me mi) (i : Fin mi) :
    P.augmentedConstraintNormal (Fin.natAdd me i) = augmentRaw (n := n) (P.Aineq i) (P.bineq i) := by
  simp [QuadraticProgram.augmentedConstraintNormal]

/-- Helper for Chapter09 Theorem 9.2.2: the last-coordinate objective has constant gradient
`lastCoordVector`. -/
lemma lastCoordObj_hasGradientAt :
    HasGradientAt (lastCoordObj (n := n)) (lastCoordVector (n := n)) 0 := by
  -- The objective is already the continuous linear functional represented by `lastCoordVector`.
  change
    HasGradientAt
      (fun z : AugPoint ↦ inner ℝ (lastCoordVector (n := n)) z)
      (lastCoordVector (n := n))
      0
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun :
      (fun z : AugPoint ↦ inner ℝ (lastCoordVector (n := n)) z) =
        (InnerProductSpace.toDual ℝ AugPoint (lastCoordVector (n := n))) := by
    ext z
    simp [InnerProductSpace.toDual_apply_apply]
  -- Repackage the inner-product functional through the Riesz map and use linearity.
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ AugPoint (lastCoordVector (n := n))).hasFDerivAt

/-- Helper for Chapter09 Theorem 9.2.2: every feasible primal point yields an augmented witness
for the Chapter 8 descent/constraint system. -/
lemma mem_augmentedConstraintSystem_of_feasible
    (P : QuadraticProgram n me mi) {x : Point} (hx : x ∈ P.feasibleSet) :
    augmentRaw (n := n) x.ofLp (-1 : ℝ) ∈ P.augmentedConstraintSystem := by
  rcases (P.mem_feasibleSet_iff x).1 hx with ⟨hEq, hIneq⟩
  refine ⟨?_, ?_⟩
  · -- The augmented point descends because its last coordinate is `-1`.
    rw [mem_descentDirections_iff]
    have hinner :
        inner ℝ (augmentRaw (n := n) x.ofLp (-1 : ℝ)) (lastCoordVector (n := n)) = -1 := by
      simp [QuadraticProgram.lastCoordVector, inner_augmentRaw_augmentRaw]
    have hdesc :
        inner ℝ (augmentRaw (n := n) x.ofLp (-1 : ℝ)) (lastCoordVector (n := n)) < 0 := by
      rw [hinner]
      norm_num
    simpa [lastCoordObj_hasGradientAt.gradient] using hdesc
  · constructor
    · -- Equality rows become the original primal equalities after expanding the augmented pairing.
      intro i hi
      rcases hi with ⟨j, rfl⟩
      rw [augmentedConstraintNormal_castAdd, inner_augmentRaw_augmentRaw]
      have hrow : dotProduct x.ofLp (P.Aeq j) = P.beq j := by
        simpa [Matrix.mulVec, dotProduct, mul_comm, mul_left_comm, mul_assoc] using
          congrFun hEq j
      linarith
    · -- Inequality rows become the original primal inequalities after the same expansion.
      intro i hi
      rcases hi with ⟨j, rfl⟩
      rw [augmentedConstraintNormal_natAdd, inner_augmentRaw_augmentRaw]
      have hrow : dotProduct x.ofLp (P.Aineq j) = (P.Aineq.mulVec x) j := by
        simp [Matrix.mulVec, dotProduct, mul_comm, mul_left_comm, mul_assoc]
      rw [hrow]
      linarith [hIneq j]

/-- Helper for Chapter09 Theorem 9.2.2: an augmented equality row becomes the original equality
after rescaling by the negative last coordinate. -/
lemma rescaledAugmentedEqualityRow
    {d : AugPoint} {a : Fin n → ℝ} {b : ℝ}
    (hLast : d (Fin.last n) < 0)
    (hrow : inner ℝ d (augmentRaw (n := n) a b) = 0) :
    dotProduct (((-d (Fin.last n))⁻¹) • Fin.init d.ofLp) a = b := by
  have hlast_ne : d (Fin.last n) ≠ 0 := by
    linarith
  have hneg_ne : -d (Fin.last n) ≠ 0 := by
    exact neg_ne_zero.mpr hlast_ne
  have hrow' : dotProduct (Fin.init d.ofLp) a + d (Fin.last n) * b = 0 := by
    -- Rewrite the augmented inner product once so the head/last-coordinate split is explicit.
    rw [augPoint_eq_augmentRaw (n := n) d, inner_augmentRaw_augmentRaw] at hrow
    simpa using hrow
  have hdot : dotProduct (Fin.init d.ofLp) a = (-d (Fin.last n)) * b := by
    linarith
  have hcancel : (-d (Fin.last n))⁻¹ * (-d (Fin.last n)) = 1 := by
    exact inv_mul_cancel₀ hneg_ne
  -- Multiply the recovered row equation by the inverse scaling to isolate `b`.
  calc
    dotProduct (((-d (Fin.last n))⁻¹) • Fin.init d.ofLp) a
        = (-d (Fin.last n))⁻¹ • dotProduct (Fin.init d.ofLp) a := by
            rw [smul_dotProduct]
    _ = (-d (Fin.last n))⁻¹ * dotProduct (Fin.init d.ofLp) a := by
          rw [smul_eq_mul]
    _ = (-d (Fin.last n))⁻¹ * ((-d (Fin.last n)) * b) := by
          rw [hdot]
    _ = ((-d (Fin.last n))⁻¹ * (-d (Fin.last n))) * b := by
          ring
    _ = 1 * b := by
          rw [hcancel]
    _ = b := by
          ring

/-- Helper for Chapter09 Theorem 9.2.2: an augmented inequality row becomes the original
inequality after the same rescaling. -/
lemma rescaledAugmentedInequalityRow
    {d : AugPoint} {a : Fin n → ℝ} {b : ℝ}
    (hLast : d (Fin.last n) < 0)
    (hrow : 0 ≤ inner ℝ d (augmentRaw (n := n) a b)) :
    b ≤ dotProduct (((-d (Fin.last n))⁻¹) • Fin.init d.ofLp) a := by
  have hneg_pos : 0 < -d (Fin.last n) := by
    linarith
  have hneg_ne : -d (Fin.last n) ≠ 0 := by
    linarith
  have hscale_nonneg : 0 ≤ (-d (Fin.last n))⁻¹ := by
    exact inv_nonneg.mpr hneg_pos.le
  have hrow' : 0 ≤ dotProduct (Fin.init d.ofLp) a + d (Fin.last n) * b := by
    -- Route correction: keep the augmented normalization in one owner-level lemma before
    -- rescaling the row inequality.
    rw [augPoint_eq_augmentRaw (n := n) d, inner_augmentRaw_augmentRaw] at hrow
    simpa using hrow
  have hdotLower : (-d (Fin.last n)) * b ≤ dotProduct (Fin.init d.ofLp) a := by
    linarith
  have hcancel : (-d (Fin.last n))⁻¹ * (-d (Fin.last n)) = 1 := by
    exact inv_mul_cancel₀ hneg_ne
  have hscaled :
      ((-d (Fin.last n))⁻¹ * ((-d (Fin.last n)) * b)) ≤
        (-d (Fin.last n))⁻¹ * dotProduct (Fin.init d.ofLp) a := by
    exact mul_le_mul_of_nonneg_left hdotLower hscale_nonneg
  have hscaled' :
      (((-d (Fin.last n))⁻¹ * (-d (Fin.last n))) * b) ≤
        (-d (Fin.last n))⁻¹ * dotProduct (Fin.init d.ofLp) a := by
    simpa [mul_assoc] using hscaled
  -- The positive scaling factor can now be cancelled on the left.
  have hfinal : b ≤ (-d (Fin.last n))⁻¹ * dotProduct (Fin.init d.ofLp) a := by
    calc
      b = ((-d (Fin.last n))⁻¹ * (-d (Fin.last n))) * b := by
            rw [hcancel]
            ring
      _ ≤ (-d (Fin.last n))⁻¹ * dotProduct (Fin.init d.ofLp) a := hscaled'
  have hscaleDot :
      dotProduct (((-d (Fin.last n))⁻¹) • Fin.init d.ofLp) a =
        (-d (Fin.last n))⁻¹ * dotProduct (Fin.init d.ofLp) a := by
    rw [smul_dotProduct, smul_eq_mul]
  rw [hscaleDot]
  exact hfinal

/-- Helper for Chapter09 Theorem 9.2.2: every augmented witness of the Chapter 8 system can be
normalized to a feasible primal point. -/
lemma feasible_of_mem_augmentedConstraintSystem
    (P : QuadraticProgram n me mi) {d : AugPoint} (hd : d ∈ P.augmentedConstraintSystem) :
    (WithLp.toLp 2 (((-d (Fin.last n))⁻¹) • Fin.init d.ofLp) : Point) ∈ P.feasibleSet := by
  let x : Point := WithLp.toLp 2 (((-d (Fin.last n))⁻¹) • Fin.init d.ofLp)
  have hLast : d (Fin.last n) < 0 := by
    -- Read the last-coordinate descent condition back through the explicit augmented objective.
    have hdesc : inner ℝ d (gradient (lastCoordObj (n := n)) 0) < 0 :=
      (mem_descentDirections_iff (lastCoordObj (n := n)) 0 d).1 hd.1
    rw [lastCoordObj_hasGradientAt.gradient, QuadraticProgram.lastCoordVector,
      augPoint_eq_augmentRaw (n := n) d, inner_augmentRaw_augmentRaw] at hdesc
    simpa using hdesc
  refine (P.mem_feasibleSet_iff x).2 ?_
  constructor
  · ext i
    have hrow :
        inner ℝ d (augmentRaw (n := n) (P.Aeq i) (P.beq i)) = 0 := by
      -- The equality block of the augmented system records the original equality rows.
      simpa [augmentedConstraintNormal_castAdd] using hd.2.1 (Fin.castAdd mi i) ⟨i, rfl⟩
    have hscaled :
        dotProduct (((-d (Fin.last n))⁻¹) • Fin.init d.ofLp) (P.Aeq i) = P.beq i :=
      rescaledAugmentedEqualityRow (n := n) hLast hrow
    have hrowEval : dotProduct x.ofLp (P.Aeq i) = (P.Aeq.mulVec x) i := by
      simp [x, Matrix.mulVec, dotProduct, mul_comm, mul_left_comm, mul_assoc]
    -- Convert the normalized dot-product identity back to the matrix-row equality.
    calc
      (P.Aeq.mulVec x) i = dotProduct x.ofLp (P.Aeq i) := by
        symm
        exact hrowEval
      _ = P.beq i := by
        simpa [x] using hscaled
  · intro i
    have hrow :
        0 ≤ inner ℝ d (augmentRaw (n := n) (P.Aineq i) (P.bineq i)) := by
      -- The inequality block keeps the original `aᵢᵀ x ≥ bᵢ` rows after augmentation.
      simpa [augmentedConstraintNormal_natAdd] using hd.2.2 (Fin.natAdd me i) ⟨i, rfl⟩
    have hscaled :
        P.bineq i ≤ dotProduct (((-d (Fin.last n))⁻¹) • Fin.init d.ofLp) (P.Aineq i) :=
      rescaledAugmentedInequalityRow (n := n) hLast hrow
    have hrowEval : dotProduct x.ofLp (P.Aineq i) = (P.Aineq.mulVec x) i := by
      simp [x, Matrix.mulVec, dotProduct, mul_comm, mul_left_comm, mul_assoc]
    -- The same normalized row identity gives the primal inequality.
    calc
      P.bineq i ≤ dotProduct x.ofLp (P.Aineq i) := by
        simpa [x] using hscaled
      _ = (P.Aineq.mulVec x) i := hrowEval

/-- Helper for Chapter09 Theorem 9.2.2: the primal feasible set is empty exactly when the
augmented Chapter 8 descent/constraint system is empty. -/
lemma feasibleSet_empty_iff_augmentedConstraintSystem_empty
    (P : QuadraticProgram n me mi) :
    P.feasibleSet = ∅ ↔ P.augmentedConstraintSystem = (∅ : Set AugPoint) := by
  constructor
  · intro hEmpty
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro d hd
    have hx := feasible_of_mem_augmentedConstraintSystem P hd
    simpa [hEmpty] using hx
  · intro hEmpty
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hd := mem_augmentedConstraintSystem_of_feasible P hx
    simpa [hEmpty] using hd

/-- Helper for Chapter09 Theorem 9.2.2: primal infeasibility also empties the exact
`Sum`-indexed augmented system used by the Chapter 8 Farkas lemma. -/
lemma sumIndexedAugmentedSystemEmpty_of_feasibleSet_eq_empty
    (P : QuadraticProgram n me mi) (hEmpty : P.feasibleSet = ∅) :
    let AugIx := Fin me ⊕ Fin mi
    let eqRows : Set AugIx := Set.range Sum.inl
    let ineqRows : Set AugIx := Set.range Sum.inr
    let row : AugIx → AugPoint := fun
      | Sum.inl j => augmentRaw (n := n) (P.Aeq j) (P.beq j)
      | Sum.inr j => augmentRaw (n := n) (P.Aineq j) (P.bineq j)
    descentDirections (lastCoordObj (n := n)) 0 ∩
        {d |
          (∀ i ∈ eqRows, inner ℝ d (row i) = 0) ∧
            ∀ i ∈ ineqRows, 0 ≤ inner ℝ d (row i)} =
      (∅ : Set AugPoint) := by
  -- Route correction: prove emptiness directly on the `Sum`-indexed system, then reuse the
  -- already-stable primal-feasibility bridge only to normalize a hypothetical witness.
  dsimp
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro d hd
  have hdOld : d ∈ P.augmentedConstraintSystem := by
    refine ⟨hd.1, ?_⟩
    constructor
    · intro i hi
      rcases hi with ⟨j, rfl⟩
      -- Equality rows in the `Sum`-indexed system are exactly the old equality block rows.
      simpa [QuadraticProgram.augmentedConstraintNormal] using
        hd.2.1 (Sum.inl j) ⟨j, rfl⟩
    · intro i hi
      rcases hi with ⟨j, rfl⟩
      -- Inequality rows match the old inequality block after the same direct unpacking.
      simpa [QuadraticProgram.augmentedConstraintNormal] using
        hd.2.2 (Sum.inr j) ⟨j, rfl⟩
  have hx := feasible_of_mem_augmentedConstraintSystem P hdOld
  simpa [hEmpty] using hx

/-- Helper for Chapter09 Theorem 9.2.2: after evaluating one coordinate, the Farkas sum over
`Set.range Sum.inl` becomes an owner-level sum over `Fin me`. -/
lemma sumRangeInl_apply
    (lam : (Fin me ⊕ Fin mi) → ℝ) (v : (Fin me ⊕ Fin mi) → AugPoint)
    (k : Fin (n + 1)) :
    (∑ i : Set.range (Sum.inl : Fin me → Fin me ⊕ Fin mi), lam i • v i : AugPoint).ofLp k =
      ∑ j : Fin me, lam (Sum.inl j) * (v (Sum.inl j)).ofLp k := by
  -- Evaluate the vector sum in raw coordinates, then reindex the subtype sum by the range
  -- equivalence.
  calc
    (∑ i : Set.range (Sum.inl : Fin me → Fin me ⊕ Fin mi), lam i • v i : AugPoint).ofLp k
        = ∑ i : Set.range (Sum.inl : Fin me → Fin me ⊕ Fin mi),
            (lam i • v i : AugPoint).ofLp k := by
            simp
    _ = ∑ j : Fin me, (lam (Sum.inl j) • v (Sum.inl j) : AugPoint).ofLp k := by
          refine Fintype.sum_equiv (Equiv.Set.rangeInl (Fin me) (Fin mi)) _ _ ?_
          intro i
          rcases i with ⟨i, ⟨j, rfl⟩⟩
          simp
    _ = ∑ j : Fin me, lam (Sum.inl j) * (v (Sum.inl j)).ofLp k := by
          simp [smul_eq_mul]

/-- Helper for Chapter09 Theorem 9.2.2: after evaluating one coordinate, the Farkas sum over
`Set.range Sum.inr` becomes an owner-level sum over `Fin mi`. -/
lemma sumRangeInr_apply
    (lam : (Fin me ⊕ Fin mi) → ℝ) (v : (Fin me ⊕ Fin mi) → AugPoint)
    (k : Fin (n + 1)) :
    (∑ i : Set.range (Sum.inr : Fin mi → Fin me ⊕ Fin mi), lam i • v i : AugPoint).ofLp k =
      ∑ j : Fin mi, lam (Sum.inr j) * (v (Sum.inr j)).ofLp k := by
  -- The inequality block is reindexed by the right-range equivalence in the same scalar form.
  calc
    (∑ i : Set.range (Sum.inr : Fin mi → Fin me ⊕ Fin mi), lam i • v i : AugPoint).ofLp k
        = ∑ i : Set.range (Sum.inr : Fin mi → Fin me ⊕ Fin mi),
            (lam i • v i : AugPoint).ofLp k := by
            simp
    _ = ∑ j : Fin mi, (lam (Sum.inr j) • v (Sum.inr j) : AugPoint).ofLp k := by
          refine Fintype.sum_equiv (Equiv.Set.rangeInr (Fin me) (Fin mi)) _ _ ?_
          intro i
          rcases i with ⟨i, ⟨j, rfl⟩⟩
          simp
    _ = ∑ j : Fin mi, lam (Sum.inr j) * (v (Sum.inr j)).ofLp k := by
          simp [smul_eq_mul]

/-- Helper for Chapter09 Theorem 9.2.2: if the primal feasible set is empty, Chapter 8 Farkas
duality yields split multipliers with zero `x`-part and unit last coordinate. -/
lemma existsSplitMultiplierCertificate_of_feasibleSet_eq_empty
    (P : QuadraticProgram n me mi) (hEmpty : P.feasibleSet = ∅) :
    ∃ lamEq : EqMultiplier, ∃ lamIneq : IneqMultiplier,
      (∀ i : Fin mi, 0 ≤ lamIneq i) ∧
        (P.Aeq.transpose.mulVec lamEq + P.Aineq.transpose.mulVec lamIneq = 0) ∧
        dotProduct P.beq lamEq + dotProduct P.bineq lamIneq = 1 := by
  classical
  let row : (Fin me ⊕ Fin mi) → AugPoint := fun
    | Sum.inl j => augmentRaw (n := n) (P.Aeq j) (P.beq j)
    | Sum.inr j => augmentRaw (n := n) (P.Aineq j) (P.bineq j)
  let _ : Fintype ↑(Set.range (Sum.inl : Fin me → Fin me ⊕ Fin mi)) :=
    Fintype.ofFinite ↑(Set.range (Sum.inl : Fin me → Fin me ⊕ Fin mi))
  let _ : Fintype ↑(Set.range (Sum.inr : Fin mi → Fin me ⊕ Fin mi)) :=
    Fintype.ofFinite ↑(Set.range (Sum.inr : Fin mi → Fin me ⊕ Fin mi))
  have hDisj :
      Disjoint (Set.range (Sum.inl : Fin me → Fin me ⊕ Fin mi))
        (Set.range (Sum.inr : Fin mi → Fin me ⊕ Fin mi)) := by
    -- The equality and inequality embeddings land in disjoint summands of `Fin me ⊕ Fin mi`.
    rw [Set.disjoint_left]
    intro i hiEq hiIneq
    rcases hiEq with ⟨j, rfl⟩
    rcases hiIneq with ⟨k, hk⟩
    cases hk
  have hEmptySum :
      descentDirections (lastCoordObj (n := n)) 0 ∩
          {d |
            (∀ i ∈ Set.range (Sum.inl : Fin me → Fin me ⊕ Fin mi), inner ℝ d (row i) = 0) ∧
              ∀ i ∈ Set.range (Sum.inr : Fin mi → Fin me ⊕ Fin mi), 0 ≤ inner ℝ d (row i)} =
        (∅ : Set AugPoint) := by
    -- Route correction: keep the Chapter 8 call in the exact `Sum.inl`/`Sum.inr` spelling world
    -- returned by the Farkas theorem, and only then project coordinates.
    simpa [row] using sumIndexedAugmentedSystemEmpty_of_feasibleSet_eq_empty (n := n) P hEmpty
  obtain ⟨lam, hLamNonneg, hrepr⟩ :=
    (descentDirections_inter_constraintGradientSystem_eq_empty_iff_exists_multiplier
      (X := AugPoint) (ι := Fin me ⊕ Fin mi)
      (Set.range (Sum.inl : Fin me → Fin me ⊕ Fin mi))
      (Set.range (Sum.inr : Fin mi → Fin me ⊕ Fin mi))
      hDisj
      (lastCoordObj (n := n))
      0
      (lastCoordVector (n := n))
      row
      lastCoordObj_hasGradientAt).1 hEmptySum
  let lamEq : EqMultiplier := WithLp.toLp 2 (fun j ↦ lam (Sum.inl j))
  let lamIneq : IneqMultiplier := WithLp.toLp 2 (fun j ↦ lam (Sum.inr j))
  have hRangeInl (coord : Fin (n + 1)) :
      (∑ i : Set.range (Sum.inl : Fin me → Fin me ⊕ Fin mi), lam i • row i : AugPoint).ofLp coord =
        ∑ j : Fin me, lam (Sum.inl j) * (row (Sum.inl j)).ofLp coord := by
    -- Reindex the left-range subtype sum directly in the exact local spelling returned by Farkas.
    calc
      (∑ i : Set.range (Sum.inl : Fin me → Fin me ⊕ Fin mi), lam i • row i : AugPoint).ofLp coord
          = ∑ i : Set.range (Sum.inl : Fin me → Fin me ⊕ Fin mi),
              (lam i • row i : AugPoint).ofLp coord := by
                simp
      _ = ∑ j : Fin me, (lam (Sum.inl j) • row (Sum.inl j) : AugPoint).ofLp coord := by
            refine Fintype.sum_equiv (Equiv.Set.rangeInl (Fin me) (Fin mi)) _ _ ?_
            intro i
            rcases i with ⟨i, ⟨j, rfl⟩⟩
            simp
      _ = ∑ j : Fin me, lam (Sum.inl j) * (row (Sum.inl j)).ofLp coord := by
            simp [smul_eq_mul]
  have hRangeInr (coord : Fin (n + 1)) :
      (∑ i : Set.range (Sum.inr : Fin mi → Fin me ⊕ Fin mi), lam i • row i : AugPoint).ofLp coord =
        ∑ j : Fin mi, lam (Sum.inr j) * (row (Sum.inr j)).ofLp coord := by
    -- Reindex the right-range subtype sum in the same local spelling world.
    calc
      (∑ i : Set.range (Sum.inr : Fin mi → Fin me ⊕ Fin mi), lam i • row i : AugPoint).ofLp coord
          = ∑ i : Set.range (Sum.inr : Fin mi → Fin me ⊕ Fin mi),
              (lam i • row i : AugPoint).ofLp coord := by
                simp
      _ = ∑ j : Fin mi, (lam (Sum.inr j) • row (Sum.inr j) : AugPoint).ofLp coord := by
            refine Fintype.sum_equiv (Equiv.Set.rangeInr (Fin me) (Fin mi)) _ _ ?_
            intro i
            rcases i with ⟨i, ⟨j, rfl⟩⟩
            simp
      _ = ∑ j : Fin mi, lam (Sum.inr j) * (row (Sum.inr j)).ofLp coord := by
            simp [smul_eq_mul]
  refine ⟨lamEq, lamIneq, ?_, ?_, ?_⟩
  · -- Restrict the Farkas nonnegativity clause to the right summand.
    intro i
    simpa [lamIneq] using hLamNonneg (Sum.inr i) ⟨i, rfl⟩
  · -- Read the head coordinates of the Farkas representation to recover stationarity.
    ext k
    have hk := congrArg (fun z : AugPoint ↦ z.ofLp (Fin.castSucc k)) hrepr
    have hkSum :
        0 =
          ∑ j : Fin me, P.Aeq j k * lamEq j +
            ∑ j : Fin mi, P.Aineq j k * lamIneq j := by
      -- Projecting to a head coordinate turns the augmented representation into the owner-level
      -- scalar row combination for that coordinate.
      have hkBase :
          0 =
            (∑ i : Set.range (Sum.inl : Fin me → Fin me ⊕ Fin mi), lam i • row i : AugPoint).ofLp
                (Fin.castSucc k) +
              (∑ i : Set.range (Sum.inr : Fin mi → Fin me ⊕ Fin mi), lam i • row i : AugPoint).ofLp
                (Fin.castSucc k) := by
        simpa [QuadraticProgram.lastCoordVector, QuadraticProgram.augmentRaw, Fin.snoc_castSucc]
          using hk
      have hReindex :
            (∑ i : Set.range (Sum.inl : Fin me → Fin me ⊕ Fin mi), lam i • row i : AugPoint).ofLp
                (Fin.castSucc k) +
              (∑ i : Set.range (Sum.inr : Fin mi → Fin me ⊕ Fin mi), lam i • row i : AugPoint).ofLp
                (Fin.castSucc k) =
              ∑ j : Fin me, lam (Sum.inl j) * (row (Sum.inl j)).ofLp (Fin.castSucc k) +
                ∑ j : Fin mi, lam (Sum.inr j) * (row (Sum.inr j)).ofLp (Fin.castSucc k) := by
        exact congrArg₂ (· + ·) (hRangeInl (Fin.castSucc k)) (hRangeInr (Fin.castSucc k))
      calc
        0
            =
              (∑ i : Set.range (Sum.inl : Fin me → Fin me ⊕ Fin mi), lam i • row i : AugPoint).ofLp
                  (Fin.castSucc k) +
                (∑ i : Set.range (Sum.inr : Fin mi → Fin me ⊕ Fin mi), lam i • row i : AugPoint).ofLp
                  (Fin.castSucc k) := hkBase
        _ = ∑ j : Fin me, lam (Sum.inl j) * (row (Sum.inl j)).ofLp (Fin.castSucc k) +
              ∑ j : Fin mi, lam (Sum.inr j) * (row (Sum.inr j)).ofLp (Fin.castSucc k) := hReindex
        _ = ∑ j : Fin me, P.Aeq j k * lamEq j + ∑ j : Fin mi, P.Aineq j k * lamIneq j := by
              simp [lamEq, lamIneq, row, QuadraticProgram.augmentRaw, Fin.snoc_castSucc, mul_comm]
    calc
      (P.Aeq.transpose.mulVec lamEq + P.Aineq.transpose.mulVec lamIneq) k
          = ∑ j : Fin me, P.Aeq j k * lamEq j +
              ∑ j : Fin mi, P.Aineq j k * lamIneq j := by
                simp [Matrix.mulVec, dotProduct]
      _ = 0 := hkSum.symm
  · -- The last coordinate of the same representation gives the normalization `∑ λᵢ bᵢ = 1`.
    have hLast := congrArg (fun z : AugPoint ↦ z.ofLp (Fin.last n)) hrepr
    have hLastSum :
        1 =
          ∑ j : Fin me, P.beq j * lamEq j +
            ∑ j : Fin mi, P.bineq j * lamIneq j := by
      -- The final augmented coordinate is exactly the scalar normalization from the source proof.
      have hLastBase :
          1 =
            (∑ i : Set.range (Sum.inl : Fin me → Fin me ⊕ Fin mi), lam i • row i : AugPoint).ofLp
                (Fin.last n) +
              (∑ i : Set.range (Sum.inr : Fin mi → Fin me ⊕ Fin mi), lam i • row i : AugPoint).ofLp
                (Fin.last n) := by
        simpa [QuadraticProgram.lastCoordVector, QuadraticProgram.augmentRaw, Fin.snoc_last]
          using hLast
      have hReindex :
            (∑ i : Set.range (Sum.inl : Fin me → Fin me ⊕ Fin mi), lam i • row i : AugPoint).ofLp
                (Fin.last n) +
              (∑ i : Set.range (Sum.inr : Fin mi → Fin me ⊕ Fin mi), lam i • row i : AugPoint).ofLp
                (Fin.last n) =
              ∑ j : Fin me, lam (Sum.inl j) * (row (Sum.inl j)).ofLp (Fin.last n) +
                ∑ j : Fin mi, lam (Sum.inr j) * (row (Sum.inr j)).ofLp (Fin.last n) := by
        exact congrArg₂ (· + ·) (hRangeInl (Fin.last n)) (hRangeInr (Fin.last n))
      calc
        1
            =
              (∑ i : Set.range (Sum.inl : Fin me → Fin me ⊕ Fin mi), lam i • row i : AugPoint).ofLp
                  (Fin.last n) +
                (∑ i : Set.range (Sum.inr : Fin mi → Fin me ⊕ Fin mi), lam i • row i : AugPoint).ofLp
                  (Fin.last n) := hLastBase
        _ = ∑ j : Fin me, lam (Sum.inl j) * (row (Sum.inl j)).ofLp (Fin.last n) +
              ∑ j : Fin mi, lam (Sum.inr j) * (row (Sum.inr j)).ofLp (Fin.last n) := hReindex
        _ = ∑ j : Fin me, P.beq j * lamEq j + ∑ j : Fin mi, P.bineq j * lamIneq j := by
              simp [row, QuadraticProgram.augmentRaw, Fin.snoc_last, lamEq, lamIneq, mul_comm]
    calc
      dotProduct P.beq lamEq + dotProduct P.bineq lamIneq
          = ∑ j : Fin me, P.beq j * lamEq j +
              ∑ j : Fin mi, P.bineq j * lamIneq j := by
                simp [dotProduct]
      _ = 1 := hLastSum.symm

/-- Helper for Chapter09 Theorem 9.2.2: the certificate ray stays in the Chapter 9 dual-feasible
set for every nonnegative scaling factor. -/
lemma dualRay_mem_dualFeasibleSet
    (P : QuadraticProgram n me mi) {lamEq : EqMultiplier} {lamIneq : IneqMultiplier}
    (hLamIneqNonneg : ∀ i : Fin mi, 0 ≤ lamIneq i)
    (hStationary : P.Aeq.transpose.mulVec lamEq + P.Aineq.transpose.mulVec lamIneq = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    P.dualRay lamEq lamIneq t ∈ P.dualFeasibleSet := by
  refine (P.mem_dualFeasibleSet_iff _).2 ?_
  constructor
  · -- Scale the stationary certificate and compare it to the fixed choice `y = -g`.
    change
      P.Aeq.transpose.mulVec (t • lamEq) + P.Aineq.transpose.mulVec (t • lamIneq) =
        (-P.g) + P.g
    calc
      P.Aeq.transpose.mulVec (t • lamEq) + P.Aineq.transpose.mulVec (t • lamIneq)
          = t • (P.Aeq.transpose.mulVec lamEq) + t • (P.Aineq.transpose.mulVec lamIneq) := by
              rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
      _ = t • (P.Aeq.transpose.mulVec lamEq + P.Aineq.transpose.mulVec lamIneq) := by
            rw [smul_add]
      _ = 0 := by
            rw [hStationary, smul_zero]
      _ = (-P.g) + P.g := by
            simp
  · -- Inequality multipliers stay nonnegative under a nonnegative scalar multiple.
    refine (P.mem_admissibleMultiplierSet_iff _).2 ?_
    intro i
    simpa [QuadraticProgram.dualRay] using mul_nonneg ht (hLamIneqNonneg i)

/-- Helper for Chapter09 Theorem 9.2.2: the certificate ray makes the Chapter 9 dual objective
grow affinely with slope `1`. -/
lemma dualObjective_dualRay_eq_add
    (P : QuadraticProgram n me mi) (hG : P.G.PosDef)
    {lamEq : EqMultiplier} {lamIneq : IneqMultiplier}
    (hValue : dotProduct P.beq lamEq + dotProduct P.bineq lamIneq = 1) (t : ℝ) :
    P.dualObjective hG (P.dualRay lamEq lamIneq t) =
      P.dualObjective hG (P.dualRay lamEq lamIneq 0) + t := by
  letI : Invertible P.G := hG.isUnit.invertible
  -- Only the linear multiplier term changes along the ray; the `y = -g` energy term is fixed.
  rw [QuadraticProgram.dualObjective, QuadraticProgram.dualObjective]
  simp only [QuadraticProgram.dualRay, zero_smul, dotProduct_zero, add_zero]
  change
    P.beq.ofLp ⬝ᵥ (t • lamEq.ofLp) + P.bineq.ofLp ⬝ᵥ (t • lamIneq.ofLp) -
        (1 / 2 : ℝ) * (-P.g).ofLp ⬝ᵥ (⅟ P.G).mulVec (-P.g).ofLp =
      (P.beq.ofLp ⬝ᵥ 0 + P.bineq.ofLp ⬝ᵥ 0 -
        (1 / 2 : ℝ) * (-P.g).ofLp ⬝ᵥ (⅟ P.G).mulVec (-P.g).ofLp) + t
  have hlinear :
      P.beq.ofLp ⬝ᵥ (t • lamEq.ofLp) + P.bineq.ofLp ⬝ᵥ (t • lamIneq.ofLp) = t := by
    rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc
      t * (P.beq.ofLp ⬝ᵥ lamEq.ofLp) + t * (P.bineq.ofLp ⬝ᵥ lamIneq.ofLp)
          = t * ((P.beq.ofLp ⬝ᵥ lamEq.ofLp) + (P.bineq.ofLp ⬝ᵥ lamIneq.ofLp)) := by
              ring
      _ = t := by
            rw [hValue, mul_one]
  have hzero : P.beq.ofLp ⬝ᵥ 0 + P.bineq.ofLp ⬝ᵥ 0 = 0 := by
    simp
  rw [hlinear, hzero]
  ring

/-- Chapter09 Theorem 9.2.2: if `G` is positive definite, then the primal problem
`(9.1.1)`-`(9.1.3)` is infeasible if and only if the dual problem `(9.2.8)`-`(9.2.10)` is
unbounded above. -/
theorem primalInfeasible_iff_dualUnboundedAbove
    (P : QuadraticProgram n me mi) (hG : P.G.PosDef) :
    P.feasibleSet = ∅ ↔ ¬ BddAbove ((P.dualObjective hG) '' P.dualFeasibleSet) := by
  constructor
  · intro hEmpty
    rcases existsSplitMultiplierCertificate_of_feasibleSet_eq_empty (n := n) P hEmpty with
      ⟨lamEq, lamIneq, hLamIneqNonneg, hStationary, hValue⟩
    let baseValue := P.dualObjective hG (P.dualRay lamEq lamIneq 0)
    rw [not_bddAbove_iff]
    intro b
    let t : ℝ := max 0 (b - baseValue) + 1
    have ht_nonneg : 0 ≤ t := by
      -- The chosen scale is positive, so the dual ray stays feasible.
      dsimp [t]
      linarith [le_max_left 0 (b - baseValue)]
    have hmem :
        P.dualObjective hG (P.dualRay lamEq lamIneq t) ∈
          (P.dualObjective hG) '' P.dualFeasibleSet := by
      refine ⟨P.dualRay lamEq lamIneq t, ?_, rfl⟩
      exact dualRay_mem_dualFeasibleSet (n := n) P hLamIneqNonneg hStationary ht_nonneg
    have hgt : b < P.dualObjective hG (P.dualRay lamEq lamIneq t) := by
      have hray :
          P.dualObjective hG (P.dualRay lamEq lamIneq t) = baseValue + t := by
        simpa [baseValue] using dualObjective_dualRay_eq_add (n := n) P hG hValue t
      have hmax : b - baseValue ≤ max 0 (b - baseValue) := le_max_right 0 (b - baseValue)
      dsimp [t] at ht_nonneg
      rw [hray]
      linarith
    exact ⟨P.dualObjective hG (P.dualRay lamEq lamIneq t), hmem, hgt⟩
  · intro hUnbounded
    -- Weak duality bounds the whole dual-feasible image above by the objective at any feasible
    -- primal point, so an unbounded dual image forces primal infeasibility.
    by_contra hFeasible
    rcases (Set.nonempty_iff_ne_empty.mpr hFeasible) with ⟨x, hx⟩
    have hBdd : BddAbove ((P.dualObjective hG) '' P.dualFeasibleSet) := by
      refine ⟨P.objective x, ?_⟩
      rintro z ⟨dual, hdualMem, rfl⟩
      have hdual : P.IsDualFeasible dual := (P.mem_dualFeasibleSet_iff dual).1 hdualMem
      exact P.dualObjective_le_objective_of_isDualFeasible_of_feasible hG hdual hx
    exact hUnbounded hBdd

end QuadraticProgram
