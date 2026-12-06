/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableSweep
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Exercise_20_6_6

/-! The first `m-1` entries of the Exercise 20.13(b) output are baby powers;
the next `m-1` are giant powers. Reuse that exact order in the degree sweep. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial EdFComplexity

private theorem baby_at {m i : ℕ} (hi : i < m-1) :
    (babyGiantExponents m)[i]? = some (i+1) := by
  simp only [babyGiantExponents]
  rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map,
    List.getElem?_range hi]
  rfl

private theorem giant_at {m i : ℕ} (hi : i < m-1) :
    (babyGiantExponents m)[m-1+i]? = some ((i+1)*m) := by
  simp only [babyGiantExponents]
  rw [List.getElem?_append_right (by simp)]
  simp [List.getElem?_range hi]

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Evaluate the DDF sweep directly on the ordered polynomial representatives
specified by part (b). Index zero in the baby family is the unstored `X`. -/
noncomputable def sweepTableOutput (m d : ℕ) (f : F[X]) (b : List F[X]) :=
  tableSweep (fun j => b[m-1+(j-1)]?.getD 0)
    (fun i => if i=0 then X else b[i-1]?.getD 0) m d 0 f []

theorem sweepTableOutput_correct (D : DdfLoop F) {m : ℕ} (b : List F[X])
    (hm : 0 < m) (covered : D.f.natDegree ≤ (m-1)*m)
    (size : b.length = (babyGiantExponents m).length)
    (values : ∀ i : Fin b.length, AdjoinRoot.mk D.f (b.get i) =
      (AdjoinRoot.root D.f)^(Fintype.card F^((babyGiantExponents m)[i.val]?.getD 0))) :
    distinctDegreeDecomposition D.f (sweepTableOutput m D.f.natDegree D.f b) := by
  have len : b.length = m-1+(m-1) := by simpa [babyGiantExponents] using size
  have readEntry (idx e : ℕ) (ok : idx < b.length)
      (matchExp : (babyGiantExponents m)[idx]? = some e) :
      D.f ∣ (b[idx]?.getD 0) - X^(Fintype.card F^e) := by
    apply AdjoinRoot.mk_eq_mk.mp
    have h := values ⟨idx,ok⟩
    simpa [List.getElem?_eq_getElem ok, matchExp, AdjoinRoot.mk_X] using h
  apply tableSweep_correct D _ _ hm covered
  · intro j pos lt
    have n : j-1 < m-1 := by omega
    exact readEntry _ _ (by omega) (by simpa [Nat.sub_add_cancel pos] using giant_at n)
  · intro i lt
    split
    · rename_i eq
      simp [eq]
    · rename_i nz
      have n : i-1 < m-1 := by omega
      exact readEntry _ _ (by omega) (by simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero nz)] using baby_at n)

end ANTLocal.Ch20.FastFactor
