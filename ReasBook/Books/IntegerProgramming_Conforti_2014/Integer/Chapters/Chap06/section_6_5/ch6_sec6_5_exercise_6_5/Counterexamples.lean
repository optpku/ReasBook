/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap06.section_6_5.ch6_sec6_5_exercise_6_5.Tableau

namespace Exercise65
open scoped Matrix
noncomputable section
abbrev I := Fin 1

def tie : Program I I := ⟨1,1,1,0,0⟩
def negative : Program I I := ⟨!![2],!![-2],![-2],0,![-1]⟩
def fractional : Program I I := ⟨!![2],!![1],![1],0,![-1]⟩

/-- Both optima satisfy the basic integrality condition of page 276.
The choice (-1,2) violates the conclusion, whereas (1,0) solves the IP. -/
theorem tied_optima :
    tie.A.det = 1 ∧ tie.A.det ≠ 0 ∧ tie.reduced = 0 ∧ 0 ≤ tie.reduced ∧
    (∀ i, IsGreatest (Set.range (tie.coeff i)) 1) ∧
    (∀ i, ((tie.A.det.natAbs : ℚ)-1)*1 ≤ tie.rhs i) ∧ tie.Bound ∧
    tie.Best ![-1] ![2] ∧ (![-1] : I → ℤ) 0 < 0 ∧
    tie.Best ![1] ![0] ∧ tie.Solves ![1] ![0] := by
  have hd : tie.A.det ≠ 0 := by simp [tie]
  have zero : tie.reduced = 0 := by ext j; simp [Program.reduced,tie]
  have best (z y : I → ℤ) (eq : Feasible tie.A tie.C tie.b z y) : tie.Best z y := by
    exact ⟨(tie.tableau_iff hd _ _).mpr eq,fun _ _ _ => by simp [Program.cost,zero]⟩
  have hm (i) : IsGreatest (Set.range (tie.coeff i)) 1 := by
    have val (j) : tie.coeff i j = 1 := by simp [Program.coeff,tie,Subsingleton.elim i j]
    exact ⟨⟨0,val _⟩, by rintro _ ⟨j,rfl⟩; exact (val j).le⟩
  have rhs (i) : tie.rhs i = 1 := by simp [tie,Program.rhs]
  have ok : tie.Best ![1] ![0] := by
    apply best
    constructor
    · intro j; fin_cases j; simp
    ext i; fin_cases i; norm_num [tie]
  refine ⟨by simp [tie],hd,zero,zero.ge,hm,?_,?_,best _ _ ?_,by norm_num,ok,
    tie.solves_of_nonneg hd ok (by intro i; fin_cases i; simp)⟩
  · intro i; rw [rhs]; norm_num [tie]
  · intro i; rw [rhs,show tie.A.det = 1 by simp [tie]]; norm_num
  constructor
  · intro j; fin_cases j; simp
  ext i; fin_cases i; norm_num [tie]

/-- The literal all-optima assertion, with the row maximum taken over
the nonbasic columns only. -/
def Printed : Prop :=
  ∀ (P : Program I I) (m : I → ℚ), P.A.det ≠ 0 → 0 ≤ P.reduced →
    (∀ i, IsGreatest (Set.range (P.coeff i)) (m i)) →
    (∀ i, ((P.A.det.natAbs : ℚ)-1)*m i ≤ P.rhs i) →
    ∀ z y, P.Best z y → 0 ≤ z

theorem printed_false : ¬ Printed := by
  obtain ⟨_,hd,_,dual,hm,b,_,bad,neg,_⟩ := tied_optima
  exact fun h => neg.not_ge (h tie (fun _ => 1) hd dual hm b _ _ bad 0)

/-- With strict reduced cost, an all-negative row still allows the original
bound to be met by a negative right-hand side. The IP itself is feasible. -/
theorem negative_maximum :
    negative.A.det = 2 ∧ (∀ j, 0 < negative.reduced j) ∧
    (∀ i, IsGreatest (Set.range (negative.coeff i)) (-1)) ∧
    (∀ i, ((negative.A.det.natAbs : ℚ)-1)*(-1) = negative.rhs i) ∧
    ¬ negative.Bound ∧ negative.Best ![-1] ![0] ∧
    (∀ w v, negative.Best w v → w 0 = -1) ∧
    Feasible negative.A negative.C negative.b ![0] ![1] := by
  have det : negative.A.det = 2 := by norm_num [negative,I,Matrix.det_fin_one]
  have hd : negative.A.det ≠ 0 := by rw [det]; norm_num
  have rc (j) : negative.reduced j = 1 := by
    fin_cases j; norm_num [negative,Program.reduced]
  have val (i j) : negative.coeff i j = -1 := by
    fin_cases i; fin_cases j
    norm_num [negative,I,Program.coeff,Matrix.inv_def,Matrix.adjugate_fin_one,
      Matrix.det_fin_one,Matrix.mul_apply,Ring.inverse_eq_inv]
  have rhs (i) : negative.rhs i = -1 := by
    fin_cases i
    norm_num [negative,I,Program.rhs,Matrix.inv_def,Matrix.adjugate_fin_one,
      Matrix.det_fin_one,Matrix.mulVec,dotProduct,Ring.inverse_eq_inv]
  have hm (i) : IsGreatest (Set.range (negative.coeff i)) (-1) :=
    ⟨⟨0,val i _⟩,by rintro _ ⟨j,rfl⟩; exact (val i j).le⟩
  have opt : negative.Best ![-1] ![0] := by
    constructor
    · constructor
      · intro j; fin_cases j; simp
      intro i; fin_cases i; norm_num [rhs,val,I]
    intro w v hv
    have hv0 : 0 ≤ v 0 := hv.1 0
    simpa [Program.cost,rc,I] using hv0
  refine ⟨det,fun j => by rw [rc]; norm_num,hm,fun i => by rw [det,rhs]; norm_num,?_,opt,?_,?_⟩
  · intro h
    have p : 0 ≤ negative.rhs 0 := ((negative.bound_iff hd (fun _ => -1) hm).mp h).1 0
    rw [rhs] at p
    norm_num at p
  · intro w v hv
    have le := hv.2 _ _ opt.1
    have nn : 0 ≤ v 0 := hv.1.1 0
    have n : v 0 ≤ 0 := by simpa [Program.cost,rc,I] using le
    have eq := hv.1.2 0
    norm_num [I,rhs,val,show v 0 = 0 by omega] at eq
    exact_mod_cast eq
  constructor
  · intro j; fin_cases j; simp
  ext i; fin_cases i; norm_num [negative,I,Matrix.mulVec,dotProduct]

/-- Basic integrality can force a positive nonbasic value even with
strict reduced costs. Here the D−1 bound is attained. -/
theorem nonzero_optimum :
    fractional.A.det = 2 ∧ (∀ j, 0 < fractional.reduced j) ∧
    fractional.Bound ∧ fractional.Best ![0] ![1] ∧
    ¬ ∃ w, fractional.Tableau w 0 := by
  have det : fractional.A.det = 2 := by norm_num [fractional,I,Matrix.det_fin_one]
  have hd : fractional.A.det ≠ 0 := by rw [det]; norm_num
  have rc (j) : fractional.reduced j = 1 := by fin_cases j; norm_num [fractional,Program.reduced]
  have hv (i j) : fractional.coeff i j = 1/2 := by
    fin_cases i; fin_cases j
    norm_num [fractional,I,Program.coeff,Matrix.inv_def,Matrix.adjugate_fin_one,
      Matrix.det_fin_one,Matrix.mul_apply,Ring.inverse_eq_inv]
  have rhs (i) : fractional.rhs i = 1/2 := by
    fin_cases i
    norm_num [fractional,I,Program.rhs,Matrix.inv_def,Matrix.adjugate_fin_one,
      Matrix.det_fin_one,Matrix.mulVec,dotProduct,Ring.inverse_eq_inv]
  have pos (w v) (h : fractional.Tableau w v) : 1 ≤ v 0 := by
    have nonneg : 0 ≤ v 0 := h.1 0
    have eq := ((fractional.tableau_iff hd _ _).mp h).2
    have e := congrFun eq 0
    norm_num [fractional,I,Matrix.mulVec,dotProduct] at e
    omega
  refine ⟨det,fun j => by rw [rc]; norm_num,?_,⟨?_,?_⟩,?_⟩
  · have hm (i) : IsGreatest (Set.range (fractional.coeff i)) (1/2) :=
      ⟨⟨0,hv i _⟩,by rintro _ ⟨j,rfl⟩; exact (hv i j).le⟩
    rw [fractional.bound_iff hd (fun _ => 1/2) hm]
    exact ⟨fun i => by change 0 ≤ _; rw [rhs]; norm_num,fun i => by rw [det,rhs]; norm_num⟩
  · constructor
    · intro j; fin_cases j; simp
    intro i; fin_cases i; norm_num [rhs,hv,I]
  · intro w v h
    simpa [Program.cost,rc,I] using (show (1:ℝ) ≤ v 0 by exact_mod_cast pos w v h)
  rintro ⟨w,h⟩
  have := pos _ _ h
  simp at this
end
end Exercise65

namespace Exercise65.RationalExample
open scoped Matrix
def AB : Matrix (Fin 1) (Fin 1) ℚ := 1
def AN : Matrix (Fin 1) (Fin 2) ℚ := !![3/2,1/2]
def rhs : Fin 1 → ℚ := ![1/2]
noncomputable def price : Fin 2 → ℚ := (0 : Fin 1 → ℚ) ᵥ* (AB⁻¹ * AN) - ![-1,-2]
def feasible (z : ℤ) (y : Fin 2 → ℤ) :=
  0 ≤ y ∧ (z:ℚ) = (AB⁻¹ *ᵥ rhs) 0 - ∑ j, (AB⁻¹ * AN) 0 j * (y j : ℚ)
noncomputable def objective (y : Fin 2 → ℤ) := ∑ j, price j * (y j : ℚ)

/-- Chapter 6 starts with rational data. The determinant of the unscaled
basis need not count residue classes even if it happens to equal 1. -/
theorem unscaled_failure :
    AB.det = 1 ∧ (∀ j, 0 < price j) ∧
    IsGreatest (Set.range ((AB⁻¹ * AN) 0)) (3/2) ∧
    (|AB.det|-1)*(3/2) ≤ (AB⁻¹ *ᵥ rhs) 0 ∧
    feasible (-1) ![1,0] ∧ feasible 0 ![0,1] ∧
    (∀ z y, feasible z y → objective ![1,0] ≤ objective y) ∧
    (∀ z y, feasible z y → objective y ≤ objective ![1,0] → z = -1) := by
  have pos (z y) (h : feasible z y) : 2*z+3*y 0+y 1 = 1 := by
    have eq := h.2
    norm_num [AB,AN,rhs,Fin.sum_univ_two] at eq
    exact_mod_cast (show 2*(z:ℚ)+3*(y 0:ℚ)+(y 1:ℚ) = 1 by linarith)
  have value (y) : objective y = ((y 0 + 2*y 1 : ℤ):ℚ) := by
    norm_num [objective,price,Fin.sum_univ_two,add_comm]
  refine ⟨by simp [AB],?_,?_,by norm_num [AB,rhs],?_,?_,?_,?_⟩
  · intro j; fin_cases j <;> norm_num [price]
  · refine ⟨⟨0,by norm_num [AB,AN]⟩,?_⟩
    rintro _ ⟨j,rfl⟩; fin_cases j <;> norm_num [AB,AN]
  · constructor
    · intro i; fin_cases i <;> norm_num
    norm_num [AB,AN,rhs,Fin.sum_univ_two]
  · constructor
    · intro i; fin_cases i <;> norm_num
    norm_num [AB,AN,rhs,Fin.sum_univ_two]
  · intro z y h
    have nn : 0 ≤ y 0 := h.1 0
    have nn' : 0 ≤ y 1 := h.1 1
    have eq := pos z y h
    rw [value,value]
    norm_cast
    simp
    by_cases e : y 1 = 0 <;> by_cases e2 : y 0 = 0 <;> omega
  intro z y h hmin
  have nn : 0 ≤ y 0 := h.1 0
  have nn' : 0 ≤ y 1 := h.1 1
  have eq := pos z y h
  rw [value,value] at hmin
  norm_cast at hmin
  simp at hmin
  by_cases e : y 1 = 0 <;> by_cases e2 : y 0 = 0 <;> omega
end Exercise65.RationalExample
