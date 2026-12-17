/-
Authors: Yankun Wang
-/

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
@[expose] public section
open MeasureTheory ProbabilityTheory

def uniformIntegerSampleSpace (m n : ℕ) : Set (Fin m → ℕ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc 1 n

/-- Product of the m uniform laws on {1,...,n}; n>0 in source-facing statements. -/
noncomputable def uniformIntegerLaw (m n : ℕ) : Measure (Fin m → ℕ) :=
  Measure.pi fun _ : Fin m ↦ uniformOn (Set.Icc 1 n)

theorem mem_uniformIntegerSampleSpace_apply {m n : ℕ} {x : Fin m → ℕ}
    (hx : x ∈ uniformIntegerSampleSpace m n) (i : Fin m) : x i ∈ Set.Icc 1 n :=
  hx i (Set.mem_univ i)

theorem uniformIntegerLaw_eq_pi (m n : ℕ) :
    uniformIntegerLaw m n = Measure.pi fun _ : Fin m ↦ uniformOn (Set.Icc 1 n) := rfl

theorem measurable_coord_uniformIntegerLaw {m n : ℕ} (i : Fin m) :
    Measurable fun x : Fin m → ℕ ↦ x i := measurable_pi_apply i

private theorem uniform_interval_probability {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (uniformOn (Set.Icc 1 n)) :=
  isProbabilityMeasure_uniformOn (Set.finite_Icc 1 n) ⟨1, by simp; omega⟩

theorem hasLaw_coord_uniformIntegerLaw {m n : ℕ} (hn : 0 < n) (i : Fin m) :
    HasLaw (fun x : Fin m → ℕ ↦ x i) (uniformOn (Set.Icc 1 n)) (uniformIntegerLaw m n) := by
  letI := uniform_interval_probability hn
  exact (measurePreserving_eval (fun _ : Fin m ↦ uniformOn (Set.Icc 1 n)) i).hasLaw

theorem iIndepFun_coord_uniformIntegerLaw (m n : ℕ) (hn : 0 < n) :
    iIndepFun (fun i : Fin m ↦ fun x : Fin m → ℕ ↦ x i) (uniformIntegerLaw m n) := by
  letI := uniform_interval_probability hn
  exact iIndepFun_pi (fun _ ↦ aemeasurable_id)

theorem uniform_integer_model {m n : ℕ} (_hm : 2 ≤ m) (hn : 2 ≤ n) :
    (∀ i : Fin m, HasLaw (fun x : Fin m → ℕ ↦ x i) (uniformOn (Set.Icc 1 n))
        (uniformIntegerLaw m n)) ∧
      iIndepFun (fun i : Fin m ↦ fun x : Fin m → ℕ ↦ x i) (uniformIntegerLaw m n) := by
  exact ⟨hasLaw_coord_uniformIntegerLaw (by omega), iIndepFun_coord_uniformIntegerLaw m n (by omega)⟩
end
