/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Hash fibers, maximum occupancy, load, and collisions

The context of Exercise 8.7.3 (book Exercise 8.49): an ε-almost universal family
`Φ : R → S → T` together with a key `H : Ω → R` uniform on the finite key set `R`, and a
probability measure `P` on `Ω`.

The source's random variables are the maximum occupancy `M = max {N t : t ∈ T}` and the load
`L s = #{i ∈ I : Φ (H ω) s = Φ (H ω) i}`, and its collision event `C` is that `Φ (H ω) i =
Φ (H ω) j` for some distinct `i, j ∈ I`. Since a maximum over target values only depends on the
fibers of `i ↦ Φ (H ω) i` on `I`, the maximum occupancy is computed here as the supremum of the
fiber sizes over `i ∈ I`; `fiber` is the honest concrete data owning these counts.
-/

open MeasureTheory ProbabilityTheory

public section

universe uR uS uT uΩ

namespace HashFamily

/-- The context of Exercise 8.7.3: a finite input set `S`, a finite target set `T`, a finite key
set `R`, a hash family `Φ : R → S → T` that is `ε`-almost universal, a probability space `Ω` with
measure `P`, and a random key `H : Ω → R` that is uniformly distributed over `R`. -/
structure HashSetup (R : Type uR) (S : Type uS) (T : Type uT) (Ω : Type uΩ)
    [Fintype R] [Fintype S] [Fintype T] [DecidableEq T]
    [MeasurableSpace Ω] [MeasurableSpace R] where
  /-- The hash family `Φ : R → S → T`. -/
  Φ : R → S → T
  /-- The random key `H : Ω → R`, uniformly distributed over `R`. -/
  H : Ω → R
  /-- The probability measure `P` on the sample space. -/
  P : Measure Ω
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The key `H` is measurable, hence a random variable. -/
  measurable_H : Measurable H
  /-- The key `H` is uniformly distributed over the finite key set `R`. -/
  isUniform : Measure.map H P = uniformOn (Set.univ : Set R)
  /-- The collision parameter `ε` of the almost universal family. -/
  ε : ℚ
  /-- The family `Φ` is `ε`-almost universal. -/
  isAlmostUniversal : IsAlmostUniversal Φ ε
  /-- The target set `T` is nonempty, i.e. the source's `m := |T|` is positive. -/
  card_pos : 0 < Fintype.card T

namespace HashSetup

variable {R : Type uR} {S : Type uS} {T : Type uT} {Ω : Type uΩ}
  [Fintype R] [Fintype S] [Fintype T] [DecidableEq T] [MeasurableSpace Ω] [MeasurableSpace R]

/-- The fiber `N i` of the hash of `i ∈ I` on the input set: the number of `j ∈ I` whose hash
value agrees with that of `i`, i.e. `Φ (H ω) i = Φ (H ω) j`. These are the target counts `N t`
of the source, indexed by a representative `i ∈ I` of the target value. -/
def fiber (B : HashSetup R S T Ω) (I : Finset S) (i : S) (ω : Ω) : ℕ :=
  (I.filter (fun j ↦ B.Φ (B.H ω) j = B.Φ (B.H ω) i)).card

/-- Specification of `fiber`: `j ∈ I` is counted exactly when it hashes to the same value as `i`. -/
theorem mem_fiber (B : HashSetup R S T Ω) (I : Finset S) (i : S) (ω : Ω) :
    B.fiber I i ω = (I.filter (fun j ↦ B.Φ (B.H ω) j = B.Φ (B.H ω) i)).card := sorry

/-- The maximum occupancy `M = max {N t : t ∈ T}`: the largest number of elements of `I` with the
same hash value. It is computed as the supremum of the fiber sizes `N i` over `i ∈ I`. -/
def maxCount (B : HashSetup R S T Ω) (I : Finset S) (ω : Ω) : ℕ :=
  I.sup (fun i ↦ B.fiber I i ω)

/-- Specification of the maximum occupancy `M`: when `I` is nonempty, `M` is attained by some
`i ∈ I` and dominates every fiber count `N i`. -/
theorem maxCount_spec (B : HashSetup R S T Ω) (I : Finset S) (hI : I.Nonempty) (ω : Ω) :
    (∃ i ∈ I, B.maxCount I ω = B.fiber I i ω) ∧
      ∀ i ∈ I, B.fiber I i ω ≤ B.maxCount I ω := sorry

/-- Two elements with the same hash value have equal fiber counts `N i = N j`. -/
theorem fiber_eq_of_hash_eq (B : HashSetup R S T Ω) (I : Finset S) (i j : S) (ω : Ω)
    (h : B.Φ (B.H ω) i = B.Φ (B.H ω) j) : B.fiber I i ω = B.fiber I j ω := sorry

/-- The load `L s = #{i ∈ I : Φ (H ω) s = Φ (H ω) i}` of `s ∈ S`: the number of elements of `I`
hashing to the same value as `s`. When `s ∈ I` this includes the diagonal term `i = s`. -/
def load (B : HashSetup R S T Ω) (I : Finset S) (s : S) (ω : Ω) : ℕ :=
  (I.filter (fun i ↦ B.Φ (B.H ω) s = B.Φ (B.H ω) i)).card

/-- Membership specification of the load `L s`: `i ∈ I` is counted exactly when
`Φ (H ω) s = Φ (H ω) i`. -/
theorem mem_load (B : HashSetup R S T Ω) (I : Finset S) (s i : S) (ω : Ω) :
    i ∈ I.filter (fun i ↦ B.Φ (B.H ω) s = B.Φ (B.H ω) i) ↔
      i ∈ I ∧ B.Φ (B.H ω) s = B.Φ (B.H ω) i := sorry

/-- For `s ∈ I` the load `L s` is the fiber count `N s` of `s`. -/
theorem load_eq_fiber (B : HashSetup R S T Ω) (I : Finset S) (s : S) (ω : Ω) (hs : s ∈ I) :
    B.load I s ω = B.fiber I s ω := sorry

/-- The load is bounded by the size of the input set: `L s ≤ #I`. -/
theorem load_le_card (B : HashSetup R S T Ω) (I : Finset S) (s : S) (ω : Ω) :
    B.load I s ω ≤ I.card := sorry

/-- The collision event `C` of the source: there are distinct `i, j ∈ I` with
`Φ (H ω) i = Φ (H ω) j`. -/
def collision (B : HashSetup R S T Ω) (I : Finset S) : Set Ω :=
  {ω | ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ B.Φ (B.H ω) i = B.Φ (B.H ω) j}

/-- Membership specification of the collision event, matching the source wording verbatim. -/
theorem mem_collision (B : HashSetup R S T Ω) (I : Finset S) (ω : Ω) :
    ω ∈ B.collision I ↔ ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ B.Φ (B.H ω) i = B.Φ (B.H ω) j := sorry

/-- The collision event is the complement of the event that the hashes on `I` are pairwise
distinct, i.e. that `i ↦ Φ (H ω) i` is injective on `I`. -/
theorem collision_iff_not_injective (B : HashSetup R S T Ω) (I : Finset S) (ω : Ω) :
    ω ∈ B.collision I ↔ ¬ Set.InjOn (fun i ↦ B.Φ (B.H ω) i) ↑I := sorry

/-- If the maximum occupancy exceeds `1`, then the collision event occurs. -/
theorem collision_of_one_lt_maxCount (B : HashSetup R S T Ω) (I : Finset S) (ω : Ω)
    (h : 1 < B.maxCount I ω) : ω ∈ B.collision I := sorry

/-- A fiber count exceeds `1` exactly when it contains an element distinct from its anchor. -/
theorem one_lt_fiber_iff (B : HashSetup R S T Ω) (I : Finset S) (i : S) (ω : Ω) :
    1 < B.fiber I i ω ↔ ∃ j ∈ I, j ≠ i ∧ B.Φ (B.H ω) j = B.Φ (B.H ω) i := sorry

end HashSetup

end HashFamily
