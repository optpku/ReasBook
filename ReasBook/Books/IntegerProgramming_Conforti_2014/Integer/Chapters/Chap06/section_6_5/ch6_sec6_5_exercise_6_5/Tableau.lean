/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap06.section_6_5.ch6_sec6_5_exercise_6_5.Short

namespace Exercise65
open scoped Matrix
noncomputable section

/-- Columns are already partitioned into the chosen basis and its complement.
The equality system is integral, while the objective can be real. -/
structure Program (B N : Type) where
  A : Matrix B B ℤ
  C : Matrix B N ℤ
  b : B → ℤ
  c : B → ℝ
  d : N → ℝ

namespace Program
variable {B N : Type} [Fintype B] [DecidableEq B] [Fintype N] (P : Program B N)

def coeff : Matrix B N ℚ := (P.A.map (Int.castRingHom ℚ))⁻¹ * P.C.map (Int.castRingHom ℚ)
def rhs : B → ℚ := (P.A.map (Int.castRingHom ℚ))⁻¹ *ᵥ (fun i => (P.b i : ℚ))
def reduced (j : N) : ℝ := ∑ i, P.c i * (P.coeff i j : ℝ) - P.d j
def cost (y : N → ℤ) : ℝ := ∑ j, P.reduced j * y j
def profit (z : B → ℤ) (y : N → ℤ) : ℝ :=
  (∑ i, P.c i * z i) + ∑ j, P.d j * y j

def Tableau (z : B → ℤ) (y : N → ℤ) : Prop :=
  0 ≤ y ∧ ∀ i, (z i : ℚ) = P.rhs i - ∑ j, P.coeff i j * (y j : ℚ)

def Best (z : B → ℤ) (y : N → ℤ) : Prop :=
  P.Tableau z y ∧ ∀ w v, P.Tableau w v → P.cost y ≤ P.cost v

def Solves (z : B → ℤ) (y : N → ℤ) : Prop :=
  Feasible P.A P.C P.b z y ∧ 0 ≤ z ∧
    ∀ w v, Feasible P.A P.C P.b w v → 0 ≤ w → P.profit w v ≤ P.profit z y

def rowMax (i : B) : ℚ :=
  (insert 0 (Finset.univ.image (P.coeff i))).max' ⟨0,Finset.mem_insert_self _ _⟩

def Bound := ∀ i, ((P.A.det.natAbs : ℚ)-1) * P.rowMax i ≤ P.rhs i

theorem rowMax_spec (i : B) :
    IsGreatest (insert 0 (Set.range (P.coeff i))) (P.rowMax i) := by
  let s := insert 0 (Finset.univ.image (P.coeff i))
  have eq : (↑s : Set ℚ) = insert 0 (Set.range (P.coeff i)) := by ext x; simp [s]
  rw [← eq]
  exact ⟨Finset.max'_mem s _,fun _ h => Finset.le_max' s _ h⟩

theorem tableau_iff (hd : P.A.det ≠ 0) (z : B → ℤ) (y : N → ℤ) :
    P.Tableau z y ↔ Feasible P.A P.C P.b z y := by
  let A := P.A.map (Int.castRingHom ℚ)
  let C := P.C.map (Int.castRingHom ℚ)
  let Z := fun i => (z i : ℚ)
  let Y := fun j => (y j : ℚ)
  let b := fun i => (P.b i : ℚ)
  have hdet : IsUnit A.det := by
    have e : A.det = (P.A.det : ℚ) := ((Int.castRingHom ℚ).map_det P.A).symm
    rw [e,isUnit_iff_ne_zero]
    exact_mod_cast hd
  have eq : A *ᵥ Z + C *ᵥ Y = b ↔ P.A *ᵥ z + P.C *ᵥ y = P.b := by
    simp only [funext_iff,Pi.add_apply,Matrix.mulVec,dotProduct,A,C,Z,Y,b,
      Matrix.map_apply,Int.coe_castRingHom]
    norm_cast
  unfold Tableau Feasible
  rw [← eq,← eq_sub_iff_add_eq]
  apply and_congr_right
  intro _
  change (∀ i, Z i = (A⁻¹ *ᵥ b - (A⁻¹ * C) *ᵥ Y) i) ↔ _
  rw [← funext_iff,← Matrix.mulVec_mulVec,← Matrix.mulVec_sub]
  constructor
  · intro h
    rw [h,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hdet,Matrix.one_mulVec]
  intro h
  rw [← h,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hdet,Matrix.one_mulVec]

theorem profit_eq {z : B → ℤ} {y : N → ℤ} (h : P.Tableau z y) :
    P.profit z y = (∑ i, P.c i * (P.rhs i : ℝ)) - P.cost y := by
  have row (i : B) : (z i : ℝ) = (P.rhs i : ℝ) - ∑ j, (P.coeff i j : ℝ) * (y j : ℝ) := by
    exact_mod_cast h.2 i
  simp only [profit,cost,reduced,row,mul_sub,sub_mul,Finset.sum_sub_distrib,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm (f:=fun i j => P.c i * ((P.coeff i j : ℝ) * (y j : ℝ)))]
  ring

theorem solves_of_nonneg (hd : P.A.det ≠ 0) {z : B → ℤ} {y : N → ℤ}
    (h : P.Best z y) (hz : 0 ≤ z) : P.Solves z y := by
  refine ⟨(P.tableau_iff hd _ _).mp h.1,hz,?_⟩
  intro w v hv _
  have hw := (P.tableau_iff hd _ _).mpr hv
  rw [P.profit_eq hw,P.profit_eq h.1]
  exact sub_le_sub_left (h.2 w v hw) _

theorem nonneg_short {z : B → ℤ} {y : N → ℤ} (h : P.Tableau z y) (bound : P.Bound)
    (hs : ∑ j, y j ≤ (P.A.det.natAbs : ℤ) - 1) : 0 ≤ z := by
  intro i
  have row := P.rowMax_spec i
  have le : ∑ j, P.coeff i j * (y j : ℚ) ≤ P.rhs i := by
    refine le_trans (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right
      (row.2 (Set.mem_insert_of_mem _ (Set.mem_range_self j))) (by exact_mod_cast h.1 j :
        (0:ℚ) ≤ y j))) ?_
    rw [← Finset.mul_sum,mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
      (row.2 (Set.mem_insert _ _))) (bound i)
  have hz : (0:ℚ) ≤ z i := by rw [h.2 i]; exact sub_nonneg.mpr le
  exact_mod_cast hz

/-- A zero-price column can be repeated at no cost. It is harmless for the
basic lower bounds precisely when it decreases no basic coordinate. -/
def Safe := ∀ j, P.reduced j = 0 → ∀ i, P.coeff i j ≤ 0

theorem cost_mono (dual : 0 ≤ P.reduced) {v y : N → ℤ} (le : v ≤ y) :
    P.cost v ≤ P.cost y :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (by exact_mod_cast le j) (dual j)

theorem reduce (hd : P.A.det ≠ 0) (dual : 0 ≤ P.reduced)
    {z : B → ℤ} {y : N → ℤ} (h : P.Tableau z y) :
    ∃ w v, P.Tableau w v ∧ v ≤ y ∧ P.cost v ≤ P.cost y ∧
      ∑ j, v j ≤ (P.A.det.natAbs : ℤ) - 1 := by
  obtain ⟨w,v,hv,le,hs⟩ := shorten P.A P.C P.b z y hd ((P.tableau_iff hd _ _).mp h)
  exact ⟨w,v,(P.tableau_iff hd _ _).mpr hv,le,P.cost_mono dual le,hs⟩

/-- Even with ties, every feasible instance has a bounded
representative attaining the optimum. No bound on the optimizer is assumed. -/
theorem exists_short_best (hd : P.A.det ≠ 0) (dual : 0 ≤ P.reduced)
    (feas : ∃ z y, P.Tableau z y) :
    ∃ z y, P.Best z y ∧ ∑ j, y j ≤ (P.A.det.natAbs : ℤ) - 1 := by
  classical
  let d := (P.A.det.natAbs : ℤ) - 1
  let S := {v | (∃ w, P.Tableau w v) ∧ ∑ j, v j ≤ d}
  have fin : S.Finite := by
    refine (Set.finite_Icc (0 : N → ℤ) (fun _ => d)).subset ?_
    rintro v ⟨⟨w,hv⟩,hv'⟩
    exact ⟨hv.1,fun i => (Finset.single_le_sum (f:=v) (fun j _ => hv.1 j)
      (Finset.mem_univ i)).trans hv'⟩
  have ne : S.Nonempty := by
    obtain ⟨z,y,h⟩ := feas
    obtain ⟨w,v,hv,_,_,hs⟩ := P.reduce hd dual h
    exact ⟨v,⟨w,hv⟩,hs⟩
  obtain ⟨y,ym,lt⟩ := Finset.exists_min_image fin.toFinset P.cost
    (by obtain ⟨v,hv⟩ := ne; exact ⟨v,fin.mem_toFinset.mpr hv⟩)
  obtain ⟨⟨z,h⟩,hs⟩ := fin.mem_toFinset.mp ym
  refine ⟨z,y,⟨h,?_⟩,hs⟩
  intro a u hu
  obtain ⟨w,v,hv,_,le,hv'⟩ := P.reduce hd dual hu
  exact (lt v (fin.mem_toFinset.mpr ⟨⟨w,hv⟩,hv'⟩)).trans le

theorem exists_solving_best (hd : P.A.det ≠ 0) (dual : 0 ≤ P.reduced)
    (bound : P.Bound) (feas : ∃ z y, P.Tableau z y) :
    ∃ z y, P.Best z y ∧ P.Solves z y ∧ ∑ j, y j ≤ (P.A.det.natAbs : ℤ) - 1 := by
  obtain ⟨z,y,h,hs⟩ := P.exists_short_best hd dual feas
  exact ⟨z,y,h,P.solves_of_nonneg hd h (P.nonneg_short h.1 bound hs),hs⟩

lemma tie_columns (dual : 0 ≤ P.reduced) {v y : N → ℤ} (le : v ≤ y)
    (eq : P.cost y = P.cost v) (j : N) : v j = y j ∨ P.reduced j = 0 := by
  have sum : ∑ l, P.reduced l * ((y l : ℝ) - v l) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr eq
  have pos (l) (_ : l ∈ Finset.univ) : 0 ≤ P.reduced l * ((y l : ℝ) - v l) :=
    mul_nonneg (dual l) (sub_nonneg.mpr (by exact_mod_cast le l))
  rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg pos).mp sum j (Finset.mem_univ _))
    with h|h
  · exact Or.inr h
  exact Or.inl (by exact_mod_cast (sub_eq_zero.mp h).symm)

/-- The all-optima repair, allowing harmless zero reduced costs. -/
theorem all_solve (hd : P.A.det ≠ 0) (dual : 0 ≤ P.reduced)
    (bound : P.Bound) (safe : P.Safe) {z : B → ℤ} {y : N → ℤ} (h : P.Best z y) :
    P.Solves z y := by
  obtain ⟨w,v,hv,le,hcost,hs⟩ := P.reduce hd dual h.1
  have eq := le_antisymm (h.2 _ _ hv) hcost
  apply P.solves_of_nonneg hd h
  intro i
  apply (P.nonneg_short hv bound hs i).trans
  have cmp : (w i : ℚ) ≤ z i := by
    rw [hv.2 i,h.1.2 i]
    apply sub_le_sub_left
    apply Finset.sum_le_sum
    intro j _
    rcases P.tie_columns dual le eq j with e|e
    · rw [e]
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast le j) (safe j e i)
  exact_mod_cast cmp

theorem strict (hd : P.A.det ≠ 0) (pos : ∀ j, 0 < P.reduced j)
    (bound : P.Bound) {z : B → ℤ} {y : N → ℤ} (h : P.Best z y) :
    P.Solves z y ∧ ∑ j, y j ≤ (P.A.det.natAbs : ℤ) - 1 := by
  have dual : 0 ≤ P.reduced := fun j => (pos j).le
  obtain ⟨w,v,hv,le,hcost,hs⟩ := P.reduce hd dual h.1
  have eq := le_antisymm (h.2 _ _ hv) hcost
  have vy : v = y :=
    funext fun j => (P.tie_columns dual le eq j).resolve_right (pos j).ne'
  rw [vy] at hs
  exact ⟨P.solves_of_nonneg hd h (P.nonneg_short h.1 bound hs),hs⟩

theorem unsafe_optimum (hd : P.A.det ≠ 0) {z : B → ℤ} {y : N → ℤ} (h : P.Best z y)
    (j : N) (free : P.reduced j = 0) (i : B) (bad : 0 < P.coeff i j) :
    ∃ w v, P.Best w v ∧ w i < 0 := by
  classical
  have dp : 0 < (P.A.det : ℚ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hd)
  obtain ⟨k,hk⟩ := exists_nat_gt ((z i : ℚ) / ((P.A.det : ℚ)^2 * P.coeff i j))
  have lt := (div_lt_iff₀ (mul_pos dp bad)).mp hk
  let a := (k:ℤ) * P.A.det
  let m := a * P.A.det
  have mp : 0 ≤ m := by
    unfold m a; rw [mul_assoc]; exact mul_nonneg (by positivity) (mul_self_nonneg _)
  let e : N → ℤ := Pi.single j 1
  let v := y + m • e
  let w := z - a • (P.A.adjugate *ᵥ (P.C *ᵥ e))
  have hw : P.Tableau w v := by
    apply (P.tableau_iff hd _ _).mpr
    have orig := (P.tableau_iff hd _ _).mp h.1
    constructor
    · intro l
      have ee : 0 ≤ e l := by by_cases eq : l = j <;> simp [e,eq]
      exact add_nonneg (h.1.1 l) (mul_nonneg mp ee)
    unfold w v
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_adjugate,
      Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,
      smul_smul,← orig.2]
    unfold m
    abel
  have shift (f : N → ℝ) : ∑ l, f l * (v l : ℝ) =
      (∑ l, f l * (y l : ℝ)) + f j * m := by
    simp [v,e,mul_add,Finset.sum_add_distrib,Pi.single_apply,apply_ite Int.cast]
  have eq : P.cost v = P.cost y := by unfold cost; rw [shift,free,zero_mul,add_zero]
  refine ⟨w,v,⟨hw,fun r s hs => eq.trans_le (h.2 r s hs)⟩,?_⟩
  have shiftQ : ∑ l, P.coeff i l * (v l : ℚ) =
      (∑ l, P.coeff i l * (y l : ℚ)) + P.coeff i j * m := by
    simp [v,e,mul_add,Finset.sum_add_distrib,Pi.single_apply,apply_ite Int.cast]
  have neg : (w i : ℚ) < 0 := by
    rw [hw.2 i,shiftQ]
    have old := h.1.2 i
    unfold m a
    simp only [Int.cast_mul,Int.cast_natCast]
    linarith
  exact_mod_cast neg

theorem every_iff (hd : P.A.det ≠ 0) (dual : 0 ≤ P.reduced)
    (bound : P.Bound) (feas : ∃ z y, P.Tableau z y) :
    (∀ z y, P.Best z y → 0 ≤ z) ↔ P.Safe := by
  refine ⟨fun all j free i => le_of_not_gt fun bad => ?_,
    fun safe _ _ opt => (P.all_solve hd dual bound safe opt).2.1⟩
  obtain ⟨_,_,h,_⟩ := P.exists_short_best hd dual feas
  obtain ⟨w,v,hw,neg⟩ := P.unsafe_optimum hd h j free i bad
  exact neg.not_ge (all w v hw i)

/-- The printed bound gains exactly the condition needed at negative
row maxima when the zero candidate is included. -/
theorem bound_iff (hd : P.A.det ≠ 0) (m : B → ℚ)
    (hm : ∀ i, IsGreatest (Set.range (P.coeff i)) (m i)) :
    P.Bound ↔ 0 ≤ P.rhs ∧ ∀ i, ((P.A.det.natAbs : ℚ)-1) * m i ≤ P.rhs i := by
  have nn : (0:ℚ) ≤ (P.A.det.natAbs : ℚ) - 1 := by
    apply sub_nonneg.mpr
    exact_mod_cast (show 1 ≤ P.A.det.natAbs from Int.natAbs_pos.mpr hd)
  constructor
  · intro h
    exact ⟨fun i => (mul_nonneg nn ((P.rowMax_spec i).2 (Set.mem_insert _ _))).trans (h i),
      fun i => (mul_le_mul_of_nonneg_left ((P.rowMax_spec i).2
        (Set.mem_insert_of_mem _ (hm i).1)) nn).trans (h i)⟩
  rintro ⟨pos,le⟩ i
  rcases (P.rowMax_spec i).1 with e|e
  · rw [e,mul_zero]; exact pos i
  exact (mul_le_mul_of_nonneg_left ((hm i).2 e) nn).trans (le i)
end Program
end
end Exercise65
