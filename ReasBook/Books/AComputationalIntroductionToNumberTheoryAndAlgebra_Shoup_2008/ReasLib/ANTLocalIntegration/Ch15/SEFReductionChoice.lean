/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFParityElimination
import Mathlib.Tactic

/-! First-pivot selection and first free row depend only on the source
exponents. In particular an enclosing machine cannot bias the support
through other memory containing its private square roots. -/
@[expose] public section
noncomputable section
namespace AntStatements.Ch15.SEFParityRows
attribute [local instance] Classical.propDecidable

def firstPivot (n c : ℕ) (a : ℕ → ℕ → Bool) (marks : ℕ → Bool) : ℕ :=
  if h : ∃ r, r<n ∧ marks r=false ∧ a r c=true then Nat.find h else n

theorem pivot_selected {n c r : ℕ} {a marks} (choice : PivotChoice n c r a marks) :
    firstPivot n c a marks=r := by
  unfold firstPivot
  split
  · rename_i yes
    have h:=Nat.find_spec yes
    apply Nat.le_antisymm
    · by_cases lt : r<n
      · exact Nat.find_min' yes ⟨lt,choice.usable lt⟩
      · omega
    · by_contra! early
      rcases choice.earlier _ early with marked|off <;> simp_all
  · rename_i none
    have hb:=choice.bound
    by_cases early : r<n
    · exact (none ⟨r,early,choice.usable early⟩).elim
    · omega

def reductionAt (n : ℕ) (initial : ℕ → ℕ → Bool) : ℕ → (ℕ → ℕ → Bool) × (ℕ → Bool)
  | 0 => (initial,fun _=>false)
  | c+1 =>
    let (a,marks):=reductionAt n initial c
    let r:=firstPivot n c a marks
    (updatedRows n c r a,updatedMarks r marks)

theorem Reduction.unique {n c : ℕ} {initial a marks} (h : Reduction n initial c a marks) :
    reductionAt n initial c=(a,marks) := by
  induction h with
  | start => rfl
  | next prev pick ih => simp only [reductionAt,ih,pivot_selected pick]

def freeRow (n : ℕ) (marks : ℕ → Bool) : ℕ :=
  if h : ∃ j, j<n ∧ marks j=false then Nat.find h else n

def computedSupport (n d : ℕ) (initial : ℕ → ℕ → Bool) : Finset (Fin n) :=
  let (rows,marks):=reductionAt n initial d
  (Finset.univ.filter fun k : Fin n=>rows (freeRow n marks) (d+k.val)=true)

theorem computedSupport_first {n d i : ℕ} {initial a marks} (history : Reduction n initial d a marks) (hi : i<n)
    (clear : marks i=false) (prev : ∀ j < i, marks j=true) :
    computedSupport n d initial = (Finset.univ.filter fun k : Fin n=>a i (d+k.val)=true) := by
  have someFree : ∃ j, j<n ∧ marks j=false := ⟨i,hi,clear⟩
  have first : freeRow n marks=i := by
    rw [freeRow,dif_pos someFree]
    apply Nat.le_antisymm (Nat.find_min' someFree ⟨hi,clear⟩)
    by_contra! h
    have earlier:=prev _ h
    have free:=(Nat.find_spec someFree).2
    simp_all
  simp only [computedSupport,history.unique,first]
theorem marks_count {n c : ℕ} {initial a marks} (h : Reduction n initial c a marks) :
    ((Finset.range n).filter (fun i=>marks i=true)).card ≤ c := by
  induction h with
  | start => simp
  | @next c r a marks prev pick ih =>
    have sub : ((Finset.range n).filter fun i=>updatedMarks r marks i=true) ⊆
        insert r ((Finset.range n).filter fun i=>marks i=true) := by
      intro i hi
      obtain ⟨inside,marked⟩:=Finset.mem_filter.mp hi
      by_cases eq : i=r
      · subst i;exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨inside,by simpa [updatedMarks,eq] using marked⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_insert_le ..).trans (by omega))

theorem free_exists {n d : ℕ} {initial a marks} (h : Reduction n initial d a marks) (dim : d<n) :
    ∃ i, i<n ∧ marks i=false := by
  by_contra! no
  have all : ((Finset.range n).filter (fun i=>marks i=true))=Finset.range n := by
    ext i;simp only [Finset.mem_filter,Finset.mem_range,and_iff_left_iff_imp]
    intro hi;simpa using no i hi
  have count:=marks_count h
  rw [all,Finset.card_range] at count;omega

end AntStatements.Ch15.SEFParityRows
