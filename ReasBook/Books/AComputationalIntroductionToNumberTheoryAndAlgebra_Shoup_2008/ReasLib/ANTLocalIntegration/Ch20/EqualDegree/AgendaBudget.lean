/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Agenda
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.SlotFrame
import Mathlib.Algebra.Polynomial.Degree.Operations

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open ANTLocal.Computation Polynomial

variable {F : Type*} [Field F]

/-- Dense slots encode one polynomial uniquely, including its coefficients
beyond the stored degree, which vanish by the polynomial degree bound. -/
theorem FactorSlot.unique {s : FieldRAM.State F} {stride slot : ℕ} {a b : F[X]}
    (x : FactorSlot s stride slot a) (y : FactorSlot s stride slot b) : a=b := by
  have width := x.width.symm.trans y.width
  ext j
  by_cases h : j < a.natDegree+1
  · exact (x.coefficients j h).symm.trans (y.coefficients j (by omega))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < j),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < j)]

theorem FactorPool.unique {s : FieldRAM.State F} {stride : ℕ} {ps qs : List F[X]}
    (x : FactorPool s stride ps) (y : FactorPool s stride qs) (length : ps.length=qs.length) : ps=qs :=
  List.ext_getElem length (fun i hi hj => (x i hi).unique (y i hj))

theorem FactorPool.agenda_unique {s : FieldRAM.State F} {stride : ℕ} {p₁ p₂ q₁ q₂ : List F[X]}
    (x : FactorPool s stride (p₁++q₁)) (y : FactorPool s stride (p₂++q₂))
    (done : p₁.length=p₂.length) (total : (p₁++q₁).length=(p₂++q₂).length) : p₁=p₂ ∧ q₁=q₂ :=
  List.append_inj (x.unique y total) done

theorem pool_initial_of_slot {s : FieldRAM.State F} {stride : ℕ} {f : F[X]}
    (val : FactorSlot s stride 0 f) : FactorPool s stride [f] := by
  intro i hi
  obtain rfl : i=0 := by simpa using hi
  exact val

theorem potential_cons (f : F[X]) (todo : List F[X]) :
    potential (f::todo)=potential todo+f.natDegree^2 := by
  simp only [potential,List.map_cons,List.sum_cons,Nat.add_comm]

theorem potential_pair (a b : F[X]) (todo : List F[X]) :
    potential (a::(todo++[b]))=potential todo+(a.natDegree^2+b.natDegree^2) := by
  simp only [potential,List.map_cons,List.map_append,List.map_nil,List.sum_cons,List.sum_nil,List.sum_append,Nat.add_zero]
  ac_rfl

theorem potential_trivial_pair (f a b : F[X]) (todo : List F[X])
    (identity : a*b=f) (trivial : a=1 ∨ b=1) :
    potential (f::todo)=potential todo+(a.natDegree^2+b.natDegree^2) := by
  rcases trivial with h|h
  · subst a
    simp only [one_mul] at identity
    subst f
    simp [potential_cons]
  · subst b
    simp only [mul_one] at identity
    subst f
    simp [potential_cons]

end ANTLocal.Ch20.EDFMachine
end
