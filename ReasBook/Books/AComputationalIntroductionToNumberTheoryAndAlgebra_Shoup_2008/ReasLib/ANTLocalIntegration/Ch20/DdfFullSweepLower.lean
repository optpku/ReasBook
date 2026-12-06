/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_4_Spec
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop
import Mathlib.Tactic

@[expose] public section
namespace ANTLocal.Ch20.DdfFullSweepLower
open Polynomial ANTLocal.Computation FieldRAM EdFComplexity DistinctDegree DdfMachine

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem run_succ (D : DdfLoop F) (n : ℕ) :
    let q:=Fintype.card F
    ddfRun q D (n+1)=
      if (ddfRun q D n).f=1 then ddfRun q D n else ddfStep q (ddfRun q D n) := by
  dsimp only
  unfold ddfRun
  rw [Function.iterate_succ_apply']
  rfl

/-- Before its last textbook round an irreducible residual stays the original
monic polynomial, irrespective of the available shortened implementation. -/
theorem irreducible_before_last (D : DdfLoop F) (p : Irreducible D.f) (j : ℕ)
    (before : j<D.f.natDegree) :
    let s:=ddfRun (Fintype.card F) D j
    s.f=D.f ∧ s.k=j ∧ SweepLaw D.f s := by
  let q:=Fintype.card F
  induction j with
  | zero => exact ⟨rfl,rfl,sweep_init D⟩
  | succ j ih =>
    obtain ⟨same,index,law⟩ := ih (by omega)
    have ne : (ddfRun q D j).f≠1 := by
      rw [same]; exact p.ne_one
    let s:=ddfStep q (ddfRun q D j)
    have run : ddfRun q D (j+1)=s := by rw [run_succ,if_neg ne]
    have next := sweep_step law
    have idx : s.k=j+1 := (sweep_step_data law).2.2.2.trans (congrArg (·+1) index)
    have original : D.f ∣ s.f := (next.residual_factors D.f p).mpr ⟨dvd_rfl,idx ▸ before⟩
    have residual : s.f∣D.f := ⟨_,next.reconstruct.symm.trans (mul_comm _ _)⟩
    refine ⟨?_,?_,?_⟩
    · change (ddfRun q D (j+1)).f=D.f
      rw [run]
      exact eq_of_monic_of_associated next.monic D.monic (associated_of_dvd_dvd residual original)
    · change (ddfRun q D (j+1)).k=j+1
      rw [run]; exact idx
    · change SweepLaw D.f (ddfRun q D (j+1))
      rw [run]; exact next

private theorem square_inputs_length (f h : F[X]) (q : ℕ) :
    (modularPowerSquareInputs f h q).length = Nat.size q-1 := by
  let step := fun (acc : F[X] × List F[X]) (j : ℕ) ↦
    let sq := (acc.1*acc.1)%ₘf
    (if q.testBit j then (sq*h)%ₘf else sq,acc.1::acc.2)
  have length (js : List ℕ) (s : F[X] × List F[X]) :
      (js.foldl step s).2.length = js.length+s.2.length := by
    induction js generalizing s with
    | nil => simp
    | cons j js ih => rw [List.foldl_cons,ih]; simp [step,Nat.add_comm,Nat.add_left_comm]
  change (((List.range (Nat.size q-1)).reverse.foldl step (h,[])).2.reverse).length=_
  rw [List.length_reverse,length]
  simp

theorem irreducible_sweep_shape (D : DdfLoop F) (p : Irreducible D.f) :
    let q := Fintype.card F
    let ell := D.f.natDegree
    ddfLoopLength q D=ell ∧ (∀ j<ell, (ddfRun q D j).f=D.f) ∧
      ((List.range ell).flatMap (fun j ↦ modularPowerSquareInputs D.f (ddfRun q D j).h q)).length
        =ell*(Nat.size q-1) := by
  let q := Fintype.card F
  let ell := D.f.natDegree
  have res := source_factor_list_correct D
  have len : ddfLoopLength q D=ell := by
    apply le_antisymm res.1
    by_contra! small
    have eq := (irreducible_before_last D p _ small).1
    have halt := res.2.1
    exact p.ne_one (eq.symm.trans halt)
  refine ⟨len,fun j hj => (irreducible_before_last D p j hj).1,?_⟩
  simp [List.length_flatMap,square_inputs_length,Nat.mul_comm]

/-- The unchanged input polynomial and its degree are the unique records
to serialize on the irreducible path of the full algorithm. -/
theorem irreducible_factor_list (D : DdfLoop F) (p : Irreducible D.f) :
    ddfFactorList (Fintype.card F) D=[(D.f,D.f.natDegree)] := by
  obtain ⟨_,_,⟨good,_,product⟩,_⟩ := source_factor_list_correct D
  generalize eq : ddfFactorList (Fintype.card F) D=L at *
  cases L with
  | nil =>
    have one : D.f=1 := product.symm
    exact (p.ne_one one).elim
  | cons x tail =>
    have hx := good x (by simp)
    obtain ⟨mx,nx,_,degree⟩ := hx
    cases tail with
    | nil =>
      have xf : x.1=D.f := by simpa using product
      have mem := (degree D.f p).1 (xf ▸ dvd_rfl)
      have xp : x=(D.f,D.f.natDegree) := Prod.ext xf mem.2.symm
      rw [xp]
    | cons y ys =>
      have hy := good y (by simp)
      have fac : D.f=x.1*(y.1*(ys.map Prod.fst).prod) := by simpa using product.symm
      rcases p.isUnit_or_isUnit fac with h|h
      · exact (nx (mx.eq_one_of_isUnit h)).elim
      · exact (hy.2.1 (hy.1.eq_one_of_isUnit (isUnit_of_mul_isUnit_left h))).elim

omit [Fintype F] [DecidableEq F] in
private theorem done_stable (code : Program) (input : Input F) (t n : ℕ)
    (ht : (run code input t).status=.done) : run code input (t+n)=run code input t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,run,ih]; simp [step,ht]

/-- A linear input is already outside the accelerated sweep guard. The
currently verified accelerated tape executes no field operations at all. -/
theorem shortened_linear_cost (D : DdfLoop F) (linear : D.f.natDegree=1) (fuel : ℕ)
    (stopped : (run ddfProgram (polynomialInput [Fintype.card F] [D.f]) fuel).status=.done) :
    (run ddfProgram (polynomialInput [Fintype.card F] [D.f]) fuel).fieldOps=0 := by
  let inp:=polynomialInput [Fintype.card F] [D.f]
  obtain ⟨ready,zero,_⟩ := ddfFixedCode_initial ddfTail D
  have inactive : ¬sweepGuard (ddfInit D) := by change ¬2*(0+1)≤D.f.natDegree; omega
  obtain ⟨n,done,_,ops,_⟩ := ddfProgram_finish inp D.f D.monic.ne_zero (ddfInit D) 12 ready
    (sweep_init D) inactive
  have eq : run ddfProgram inp fuel=run ddfProgram inp (12+n) := by
    rcases Nat.le_total fuel (12+n) with h|h
    · rw [←Nat.add_sub_of_le h] at done ⊢
      exact (done_stable ddfProgram inp fuel _ stopped).symm
    · rw [←Nat.add_sub_of_le h] at stopped ⊢
      exact done_stable ddfProgram inp _ _ done
  change (run ddfProgram inp fuel).fieldOps=_
  rw [eq,ops];exact zero

/-- Consequently even widening the upper-bound constant cannot turn the
shortened DDF implementation into the witness requested in Theorem 20.5.4. -/
theorem shortened_linear_excludes_lower_bound (D : DdfLoop F) (linear : D.f.natDegree=1)
    (fuel ops cells : ℕ) (out : Output F)
    (actual : Executes ddfProgram (polynomialInput [Fintype.card F] [D.f]) out fuel ops cells) :
    ¬D.f.natDegree^3*(Nat.size (Fintype.card F)-1) ≤ ops := by
  have count := (shortened_linear_cost D linear fuel actual.1).symm.trans actual.2.2.1
  have size : 2≤Nat.size (Fintype.card F) :=
    Nat.size_le_size (show 2≤Fintype.card F from Fintype.one_lt_card)
  rw [linear,one_pow,one_mul,←count]
  omega

end ANTLocal.Ch20.DdfFullSweepLower
