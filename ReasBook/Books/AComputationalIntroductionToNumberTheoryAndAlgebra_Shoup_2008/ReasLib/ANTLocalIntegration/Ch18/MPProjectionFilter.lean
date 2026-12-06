/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPStage
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPResidualRows
import Mathlib.Tactic
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F]

def projectionPort : spec := ⟨1,11,21,13,45,47,41,19,35⟩
def filterPort : spec := ⟨51,59,15,19,47,45,45,27,35⟩
def widths : List NatCommand := [.add 201 159 195,.sub 199 155 159,.mul 209 199 197]

def filteredSeq {ell : ℕ} (v : Fin ell → F) (seq : ℕ → Fin ell → F) : ℕ → F :=
  fun i ↦ ∑ j, v j * seq i j

theorem matrix_window {ell M : ℕ} {i j : ℕ} (hi : i<2*min M ell) (hj : j<ell) :
    matrixAddr ell M+2*(i*ell+j)<4*span ell M := by
  have a:=row_bound hi hj
  have b:=prefix_le ell M
  dsimp [matrixAddr,span]; omega

theorem poly_window {ell M : ℕ} {g : F[X]} (dims : dimensions ell M)
    (dg : g.natDegree≤min M ell) {j : ℕ} (hj : j≤g.natDegree) :
    polyAddr ell M+2*j<6*span ell M := by
  have := dims.scalar_room
  dsimp [polyAddr]; omega

/-- The multiplication operands are the fresh coordinate draw and the actual
archived rows of the source input. The current candidate is preserved. -/
theorem project_saved (P : Program) (s : State F) (ell M : ℕ) (seq : ℕ → Fin ell → F)
    (v : Fin ell → F) (g : F[X]) (dg : g.natDegree≤min M ell) (dm : dimensions ell M)
    (loc : Placed P 80 (rowStage projectionPort 80 112)) (pc : s.pc=80) (liv : s.status=.running)
    (regs : env s ell M) (ms : matrixSaved s ell M seq) (gs : polySaved s ell M g)
    (load : ∀ j : Fin ell, s.fields (9*span ell M+j.val)=v j) (size : s.fieldSpace≤capacity ell M) :
    ∃ n y, DetPath P s y n ∧ y.pc=112 ∧ y.status=.running ∧ env y ell M ∧
      (∀ k,150≤k → y.naturals k=s.naturals k) ∧ matrixSaved y ell M seq ∧ polySaved y ell M g ∧
      (∀ i<2*min M ell, y.fields (8*span ell M+i)=filteredSeq v seq i) ∧
      y.fieldOps=s.fieldOps+2*ell*(2*min M ell) ∧ y.fieldSpace≤capacity ell M := by
  let S:=span ell M
  have cl : ell<S:=dm.cols_lt
  have rl : 2*min M ell+4<S:=dm.rows_lt
  have hq : 0<S:=dm.size
  have aff (j : ℕ) (hj : j<ell) :
      9*S+j*1<24*S ∧ (9*S+j*1<8*S ∨ 8*S+2*min M ell≤9*S+j*1) ∧ 9*S+j*1≠16*S := by omega
  have bff (i : ℕ) (hi : i<2*min M ell) (j : ℕ) (hj : j<ell) :
      matrixAddr ell M+i*(2*ell)+j*2<24*S ∧
      (matrixAddr ell M+i*(2*ell)+j*2<8*S ∨ 8*S+2*min M ell≤matrixAddr ell M+i*(2*ell)+j*2) ∧
      matrixAddr ell M+i*(2*ell)+j*2≠16*S := by
    have b:=matrix_window hi hj
    rw [show i*(2*ell)=2*(i*ell) by ring]
    change matrixAddr ell M+2*(i*ell+j)<4*S at b
    omega
  obtain ⟨n,y,p,atY,go,nt,vals,fm,charge,room⟩:=
    row_stage P projectionPort 80 112 s loc pc liv regs.zero (capacity ell M)
     regs.columns regs.rows (regs.buffer 1 (by decide)) regs.matrix regs.one regs.two regs.stride
     (regs.buffer 0 (by decide)) (regs.buffer 8 (by decide)) size (by change 8*S+_≤24*S; omega)
     (by change 16*S<24*S; omega) (by change 16*S<8*S ∨ _; omega) aff bff
  refine ⟨n,y,p,atY,go,regs.frame (fun j hj _ _ _ ↦ nt j (by omega)),nt,?_,?_,?_,charge,room⟩
  · intro i hi j
    have hh:=matrix_window hi j.isLt
    change matrixAddr ell M+2*(i*ell+j.val)<4*S at hh
    exact (fm _ (Or.inl (by omega)) (by omega)).trans (ms i hi j)
  · intro j hj
    have hh:=poly_window dm dg hj
    change polyAddr ell M+2*j<6*S at hh
    exact (fm _ (Or.inl (by omega)) (by omega)).trans (gs j hj)
  · intro i hi
    rw [vals i hi,←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    have me:=ms i hi j
    rw [show matrixAddr ell M+i*(2*ell)+j.val*2=matrixAddr ell M+2*(i*ell+j.val) by ring,me]
    simpa only [Nat.mul_one,load j]
def rawFilter : Program := controlCode widths ++ rowStage filterPort 115 144

/-- Filter the projected sequence by the current candidate directly from
its protected odd-address representation. This is the algebraic residual
whose scalar minimal polynomial gives the exact missing lcm factor. -/
theorem filter_saved (P : Program) (s : State F) (ell M : ℕ) (seq : ℕ → Fin ell → F)
    (z : ℕ → F) (g : F[X]) (dg : g.natDegree≤min M ell) (dm : dimensions ell M)
    (loc : Placed P 112 rawFilter) (pc : s.pc=112) (liv : s.status=.running)
    (regs : env s ell M) (curr : s.naturals 159=g.natDegree)
    (ms : matrixSaved s ell M seq) (gs : polySaved s ell M g)
    (input : ∀ i<2*min M ell, s.fields (8*span ell M+i)=z i) (size : s.fieldSpace≤capacity ell M) :
    ∃ n y, DetPath P s y n ∧ y.pc=144 ∧ y.status=.running ∧ env y ell M ∧
      y.naturals 159=g.natDegree ∧ y.naturals 199=min M ell-g.natDegree ∧
      y.naturals 209=2*(min M ell-g.natDegree) ∧ y.naturals 201=g.natDegree+1 ∧
      matrixSaved y ell M seq ∧ polySaved y ell M g ∧
      (∀ i<2*(min M ell-g.natDegree), y.fields (12*span ell M+i)=MPScalar.recurrence g z i) ∧
      y.fieldOps=s.fieldOps+2*(g.natDegree+1)*(2*(min M ell-g.natDegree)) ∧ y.fieldSpace≤capacity ell M := by
  let S:=span ell M
  let d:=g.natDegree
  let N:=min M ell
  let K:=N-d
  have rl : 2*N+4<S:=dm.rows_lt
  have hq : 0<S:=dm.size
  let t:=controlState widths s
  obtain ⟨ph,pl⟩:=placed_append loc
  have prep:=control_run P 112 widths s ph pc liv
  have nt0 (j : ℕ) (h1 : j≠199) (h2 : j≠201) (h3 : j≠209) : t.naturals j=s.naturals j := by
    simp [t,widths,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,h1,h2,h3]
  have rt : env t ell M:=regs.frame (fun j _ hj _ _ ↦ nt0 j (by omega) (by omega) (by omega))
  have dreg : t.naturals 159=g.natDegree := (nt0 _ (by decide) (by decide) (by decide)).trans curr
  have d1 : t.naturals 201=d+1 := by change s.naturals 159+s.naturals 195=_; rw [curr,regs.one]
  have kr : t.naturals 199=K := by change s.naturals 155-s.naturals 159=_; rw [regs.bound,curr]
  have kr2 : t.naturals 209=2*K := by change (s.naturals 155-s.naturals 159)*s.naturals 197=_; rw [regs.bound,curr,regs.two,Nat.mul_comm]
  have pc3 : t.pc=115 := by change s.pc+1+1+1=115; rw [pc]
  have aff (j : ℕ) (hj : j<d+1) : polyAddr ell M+j*2<24*S ∧
      (polyAddr ell M+j*2<12*S ∨ 12*S+2*K≤polyAddr ell M+j*2) ∧ polyAddr ell M+j*2≠16*S := by
    have h:=poly_window dm dg (show j≤g.natDegree by exact Nat.le_of_lt_succ hj)
    change polyAddr ell M+2*j<6*S at h
    omega
  have bff (i : ℕ) (hi : i<2*K) (j : ℕ) (hj : j<d+1) :
      8*S+i*1+j*1<24*S ∧ (8*S+i*1+j*1<12*S ∨ 12*S+2*K≤8*S+i*1+j*1) ∧ 8*S+i*1+j*1≠16*S := by
    change d≤N at dg
    dsimp [K] at hi
    omega
  have dd : d≤N := dg
  obtain ⟨n,y,runY,pcY,go,nt,vals,fm,charge,room⟩:=
    row_stage P filterPort 115 144 t pl pc3 liv rt.zero (capacity ell M) d1 kr2 rt.accumulator
      (rt.buffer 0 (by decide)) rt.two rt.one rt.one (rt.buffer 4 (by decide)) (rt.buffer 8 (by decide))
      size (by change 12*S+2*K≤24*S; dsimp [K]; omega) (by change 16*S<24*S; omega)
      (by change 16*S<12*S ∨ 12*S+2*K≤16*S; dsimp [K]; omega) aff bff
  refine ⟨_,y,prep.trans runY,pcY,go,rt.frame (fun j hj _ _ _ ↦ nt j (by omega)),
    (nt _ (by decide)).trans dreg,(nt _ (by decide)).trans kr,(nt _ (by decide)).trans kr2,
    (nt _ (by decide)).trans d1,?_,?_,?_,charge,room⟩
  · intro i hi j
    have hh:=matrix_window hi j.isLt
    change matrixAddr ell M+2*(i*ell+j.val)<4*S at hh
    exact (fm _ (Or.inl (by omega)) (by omega)).trans (ms i hi j)
  · intro j hj
    have hh:=poly_window dm dg hj
    change polyAddr ell M+2*j<6*S at hh
    exact (fm _ (Or.inl (by omega)) (by omega)).trans (gs j hj)
  · intro i hi
    rw [vals _ hi]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j≤d:=Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have sumlt : i+j<2*N := by change i<2*(N-d) at hi; omega
    change s.fields (polyAddr ell M+j*2)*s.fields (8*S+i*1+j*1)=_
    rw [Nat.mul_comm j 2,gs j hj',Nat.mul_one,Nat.mul_one,Nat.add_assoc,input _ sumlt]
end ANTLocal.Ch18.MPReal
