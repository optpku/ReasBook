/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableInit
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableRun
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop
import Mathlib.Tactic

/-! One linked DDF program consumes dense baby and giant tables, retains their
backing store, and halts with the compact factorization of the original input. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial EdFComplexity ANTLocal.Computation.FieldRAM DdfMachine DistinctDegree
open ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder
open ANTLocal.Ch20.FrobeniusTestMachine

def preparedDdfCode (e : ℕ) : Program := tableInitCode e ++ tableLoopCode (e+43)

theorem preparedDdfCode_length (e : ℕ) : (preparedDdfCode e).length=324 := by
  rw [preparedDdfCode,List.length_append,tableLoopCode_length];rfl

private theorem diff_fits {F : Type*} [Field F] {n : ℕ} {a b : F[X]}
    (ha : a.degree < (n : ℕ)) (hb : b.degree < (n : ℕ)) : width (a-b) ≤ n := by
  by_cases eq : a-b=0
  · simp [width,eq]
  · have hdeg := (degree_sub_le a b).trans_lt (max_lt ha hb)
    rw [degree_eq_natDegree eq,Nat.cast_lt] at hdeg
    simpa [width,eq] using Nat.succ_le_of_lt hdeg

attribute [local irreducible] run

set_option maxRecDepth 2000 in
/-- Input port for the Frobenius-table producer. For a square-free monic
input `D.f` of positive degree, the DDF suffix physically emits a canonical
output. Its extra charges are at most `72 d^3` and its high-water mark is
bounded by the previous one or `40 d (sqrt d + 1)`. -/
theorem prepared_ddf_run {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : DdfLoop F) (P : Program) (x : Input F) (t e : ℕ) (w : TableLayout) (N : w.degree=D.f.natDegree)
    (small : w.m ≤ 2*(Nat.sqrt w.degree+1)) (G H : ℕ → F[X])
    (giants : ∀ j, 0 < j → j < w.m → D.f ∣ G j-X^(Fintype.card F^(j*w.m)))
    (babies : ∀ i, i < w.m → D.f ∣ H i-X^(Fintype.card F^i))
    (gWidth : ∀ j, 0 < j → j < w.m → (G j).degree < (w.n : ℕ))
    (bWidth : ∀ i, i < w.m → (H i).degree < (w.n : ℕ))
    (site : ∀ u < 324, P[e+u]?=(preparedDdfCode e)[u]?) (pc : (run P x t).pc=e) (live : (run P x t).status=.running)
    (deg : (run P x t).naturals 60=w.degree) (block : (run P x t).naturals 64=w.m)
    (input : ∀ i < w.n, (run P x t).fields i=D.f.coeff i)
    (giant : ∀ j, 0 < j → j < w.m → ∀ i < w.n, (run P x t).fields (w.A+(j-1)*w.n+i)=(G j).coeff i)
    (baby : ∀ j, j < w.m → ∀ i < w.n, (run P x t).fields (w.B+j*w.n+i)=(H j).coeff i) :
    ∃ ticks L, let s := run P x t
               let z := run P x (t+ticks)
               z.status=.done ∧ factorizationOutput (readOutput z) L ∧ distinctDegreeDecomposition D.f L ∧
               z.fieldOps≤s.fieldOps+72*D.f.natDegree^3 ∧
               z.fieldSpace≤max s.fieldSpace (40*D.f.natDegree*(Nat.sqrt D.f.natDegree+1)) := by
  have len : (preparedDdfCode e).length=324 := preparedDdfCode_length e
  have placing : ∀ j < (tableInitCode e++tableLoopCode (e+43)).length, P[e+j]?=(preparedDdfCode e)[j]? := by
    intro j hj;apply site j;change j < (preparedDdfCode e).length at hj;omega
  obtain ⟨boot,loop⟩ := table_placed_parts placing
  obtain ⟨dt,ready,ops,space⟩ := table_init_run D P x t e w N G H boot pc live deg block input giant baby
  obtain ⟨ft,L,done,encoded,correct,cost,ram⟩ := table_loop_run D P x (t+dt) (e+43) w N G H giants babies
    (fun j i hj1 hj hi => diff_fits (gWidth j hj1 hj) (bWidth i hi)) loop ready
  refine ⟨dt+ft,L,?_⟩;dsimp only;rw [←Nat.add_assoc t]
  refine ⟨done,encoded,correct,?_,?_⟩
  · rwa [ops] at cost
  · have room := w.space_bound small
    rw [←N]
    exact ram.trans ((max_le space (le_max_right _ _)).trans (max_le_max_left _ room))

end ANTLocal.Ch20.FastFactor
