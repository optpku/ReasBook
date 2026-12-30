/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_3.ch9_sec9_3_proposition_9_13

open Set

section Proposition915

universe u

variable {α : Type u}

/-- `hasOrbitMeetingFixedZero orbitFamily node x` means that some orbit `O ∈ 𝒪_a` attached to
`node` meets the variables fixed to `0` at `node` and also contains a coordinate where the binary
solution `x` takes the value `1`. -/
def hasOrbitMeetingFixedZero
    (orbitFamily : Set (Set α))
    (node : EnumerationNode α)
    (x : α → Bool) : Prop :=
  ∃ O ∈ orbitFamily, (O ∩ node.fixedZero).Nonempty ∧ ∃ i ∈ O, x i = true

/-- Helper for Proposition 9.15: `x` is represented by an isomorphic solution contained in some
node lying to the left of `node`. -/
def hasLeftNodeIsomorphicSolution
    (Γ : Subgroup (Equiv.Perm α))
    (leftOf : EnumerationNode α → EnumerationNode α → Prop)
    (node : EnumerationNode α)
    (x : α → Bool) : Prop :=
  ∃ nodeLeft, leftOf nodeLeft node ∧
    ∃ y ∈ nodeLeft.solutions, solutions_are_isomorphic Γ x y

namespace OrbitalFixing

variable (Γ : Subgroup (Equiv.Perm α)) (F : Set (α → Bool))

/-- Valid cuts do not remove integer solutions. Only the path fixings matter. -/
def atNode (Z U : Set α) : EnumerationNode α where
  fixedZero := Z
  fixedOne := U
  solutions := {x | x ∈ F ∧ (∀ j ∈ U, x j = true) ∧ ∀ j ∈ Z, x j = false}

/-- Orbits under the setwise stabilizer of the fixed ones. -/
def orbits (U : Set α) : Set (Set α) :=
  Set.range fun i : α => {j | ∃ π ∈ Γ, π '' U = U ∧ π i = j}

/-- The union with Z is unchanged if already fixed orbits are also included. -/
def closeZeros (Z U : Set α) : Set α :=
  Z ∪ {i | ∃ O ∈ orbits Γ U, (O ∩ Z).Nonempty ∧ i ∈ O ∧ i ∉ Z}

/-- L records the left siblings at precisely the right turns of a root path.
The unary step performs the book's simultaneous orbital fixing. -/
inductive Path : Set α → Set α → Set (EnumerationNode α) → Prop where
  | root : Path ∅ ∅ ∅
  | one {Z U L} (prev : Path Z U L) (j : α) (free : j ∉ Z ∪ U) :
      Path Z (insert j U) L
  | zero {Z U L} (prev : Path Z U L) (j : α) (free : j ∉ Z ∪ U) :
      Path (insert j Z) U (insert (atNode F Z (insert j U)) L)
  | fix {Z U L} (prev : Path Z U L) : Path (closeZeros Γ Z U) U L

/-- A common orbit supplies a relabelling sending a one to an old zero. -/
lemma move {U O : Set α} (ho : O ∈ orbits Γ U) {i j : α}
    (hi : i ∈ O) (hj : j ∈ O) :
    ∃ π ∈ Γ, π '' U = U ∧ π i = j := by
  obtain ⟨a, rfl⟩ := ho
  obtain ⟨p, hp, hpU, rfl⟩ := hi
  obtain ⟨q, hq, hqU, rfl⟩ := hj
  refine ⟨q * p⁻¹, Γ.mul_mem hq (Γ.inv_mem hp), ?_, by simp⟩
  change (q ∘ p.symm) '' U = U
  have h : p.symm '' U = U := by
    calc
      p.symm '' U = p.symm '' (p '' U) := by rw [hpU]
      _ = U := by simp [Set.image_image]
  rw [Set.image_comp, h, hqU]

variable {Γ F} {Z U : Set α} {L : Set (EnumerationNode α)}
variable (symmF : ∀ π ∈ Γ, ∀ x ∈ F, permute_binary_solution π x ∈ F)
include symmF in
lemma transfer {x : α → Bool} (hx : x ∈ F) (hu : ∀ j ∈ U, x j = true)
    {O : Set α} (ho : O ∈ orbits Γ U) (hz : (O ∩ Z).Nonempty)
    {i : α} (hi : i ∈ O) (hx1 : x i = true) :
    ∃ π ∈ Γ, permute_binary_solution π x ∈ F ∧
      (∀ j ∈ U, permute_binary_solution π x j = true) ∧
      ∃ j ∈ Z, permute_binary_solution π x j = true := by
  obtain ⟨j, hj, hjZ⟩ := hz
  obtain ⟨π, hp, hpU, rfl⟩ := move Γ ho hi hj
  refine ⟨π, hp, symmF π hp x hx, ?_, π i, hjZ, by simp [permute_binary_solution_apply, hx1]⟩
  intro k hk
  obtain ⟨a, ha, rfl⟩ := (show k ∈ π '' U by rwa [hpU])
  simpa [permute_binary_solution_apply] using hu a ha

lemma chain {x y z : α → Bool} (a : solutions_are_isomorphic Γ x y)
    (b : solutions_are_isomorphic Γ y z) : solutions_are_isomorphic Γ x z := by
  obtain ⟨p, hp, rfl⟩ := a
  obtain ⟨q, hq, rfl⟩ := b
  exact ⟨q * p, Γ.mul_mem hq hp, rfl⟩

/- Stronger path invariant. A globally feasible assignment respecting U but
violating Z has an isomorphic representative in an earlier left sibling. -/
include symmF in
lemma Path.escape (h : Path Γ F Z U L) {x : α → Bool}
    (hx : x ∈ F) (hu : ∀ j ∈ U, x j = true) (bad : ∃ i ∈ Z, x i = true) :
    ∃ b ∈ L, ∃ y ∈ b.solutions, solutions_are_isomorphic Γ x y := by
  classical
  induction h generalizing x with
  | root => simp at bad
  | one _ j _ ih => exact ih hx (fun k hk => hu k (Or.inr hk)) bad
  | @zero Z U L prev j _ ih =>
    by_cases old : ∃ i ∈ Z, x i = true
    · obtain ⟨b, hb, hy⟩ := ih hx hu old
      exact ⟨b, Or.inr hb, hy⟩
    · obtain ⟨i, hi, hi1⟩ := bad
      rcases hi with rfl | hi
      · refine ⟨_, Set.mem_insert _ _, x, ⟨hx, ?_, ?_⟩, 1, Γ.one_mem, rfl⟩
        · rintro k (rfl | hk)
          · exact hi1
          · exact hu k hk
        · intro k hk
          exact Bool.eq_false_iff.mpr fun h1 => old ⟨k, hk, h1⟩
      · exact (old ⟨i, hi, hi1⟩).elim
  | fix _ ih =>
    obtain ⟨i, hi, hi1⟩ := bad
    rcases hi with hi | ⟨O, ho, hz, hio, _⟩
    · exact ih hx hu ⟨i, hi, hi1⟩
    · obtain ⟨π, hp, hf, hu', bad'⟩ := transfer symmF hx hu ho hz hio hi1
      obtain ⟨b, hb, y, hy, hxy⟩ := ih hf hu' bad'
      exact ⟨b, hb, y, hy, chain ⟨π, hp, rfl⟩ hxy⟩

end OrbitalFixing

open OrbitalFixing

/-- Proposition 9.15. The feasible set is invariant under its symmetry group.
The left witness is constructed by induction on the actual branching path. -/
theorem left_node_contains_isomorphic_solution_of_orbit_meeting_fixed_zero
    {Γ : Subgroup (Equiv.Perm α)} {F : Set (α → Bool)}
    (symmF : ∀ π ∈ Γ, ∀ x ∈ F, permute_binary_solution π x ∈ F)
    {Z U : Set α} {L : Set (EnumerationNode α)} (path : OrbitalFixing.Path Γ F Z U L)
    (x : α → Bool) (hx : x ∈ (atNode F Z U).solutions)
    (hOrbit : hasOrbitMeetingFixedZero (orbits Γ U) (atNode F Z U) x) :
    hasLeftNodeIsomorphicSolution Γ (fun b _ => b ∈ L) (atNode F Z U) x := by
  obtain ⟨O, ho, hz, i, hi, hxi⟩ := hOrbit
  obtain ⟨π, hp, hf, hu, bad⟩ := transfer symmF hx.1 hx.2.1 ho hz hi hxi
  obtain ⟨b, hb, y, hy, hxy⟩ := path.escape symmF hf hu bad
  exact ⟨b, hb, y, hy, chain ⟨π, hp, rfl⟩ hxy⟩

theorem mem_left_isomorphic_solution_set_of_orbit_meeting_fixed_zero
    {Γ : Subgroup (Equiv.Perm α)} {F : Set (α → Bool)}
    (symmF : ∀ π ∈ Γ, ∀ x ∈ F, permute_binary_solution π x ∈ F)
    {Z U : Set α} {L : Set (EnumerationNode α)} (path : OrbitalFixing.Path Γ F Z U L)
    (x : α → Bool) (hx : x ∈ (atNode F Z U).solutions)
    (hOrbit : hasOrbitMeetingFixedZero (orbits Γ U) (atNode F Z U) x) :
    x ∈ left_isomorphic_solution_set Γ (fun b _ => b ∈ L) (atNode F Z U) :=
  left_node_contains_isomorphic_solution_of_orbit_meeting_fixed_zero symmF path x hx hOrbit

end Proposition915
