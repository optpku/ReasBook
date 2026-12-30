/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Charges

namespace CuttingStockProblem.Cells820.Transfer
open Set
variable {m : ℕ} (p : CuttingStockProblem m) (L : p.Plan)

/-- Only a singleton label class forces a particular roll to occur.
No ordering, distinctness, or choice rule for the other entries is needed. -/
def Covers : Prop :=
  ∀ s : p.Roll, (∀ t : p.Roll, Cells820.label p s = Cells820.label p t → t = s) → s ∈ L

theorem covers_mono {M : p.Plan} (h : Covers p L) (hLM : L ⊆ M) : Covers p M :=
  fun s hs => hLM (h s hs)

/-- Reflection witnesses that every extreme point has a singleton label class. -/
theorem vertex (cover : Covers p L) {s : p.Roll} {x : Axis m → ℝ}
    (hx : x ∈ (convexHull ℝ (cloud p s)).extremePoints ℝ) :
    ∃ t ∈ L, group p t = group p s ∧ point p t = x := by
  obtain ⟨t,ht,rfl⟩ := extremePoints_convexHull_subset hx
  change group p t = group p s at ht
  refine ⟨t,cover t ?_,ht,rfl⟩
  intro u hu
  obtain ⟨r,h₁,h₂,hr⟩ := mirror p hu
  have he : point p u = point p t := by
    refine (mem_extremePoints_iff_left.mp hx).2 _ (subset_convexHull ℝ _
      (show point p u ∈ cloud p s from ⟨u,h₁.trans ht,rfl⟩)) _
      (subset_convexHull ℝ _ (show point p r ∈ cloud p s from ⟨r,h₂.trans ht,rfl⟩)) ?_
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext i
    have eq : (vec p u i : ℝ) + vec p r i = 2 * vec p t i := by exact_mod_cast hr i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, point]
    linarith
  apply Subtype.ext
  funext i
  have hh : (u.val i : ℝ) = t.val i := congrFun he (some i)
  exact_mod_cast hh

/-- The only real variables are coefficients in this existence proof.
The vertices themselves are legal integral patterns from the finite list. -/
theorem combination (cover : Covers p L) (s : p.Roll) :
    ∃ (n : ℕ) (a : Fin n → p.Roll) (w : Fin n → ℝ),
      n ≤ m+2 ∧ (∀ j, a j ∈ L ∧ group p (a j) = group p s) ∧
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      ∀ i, ∑ j, w j * vec p (a j) i = (vec p s i : ℝ) := by
  classical
  let X := cloud p s
  let V := (convexHull ℝ X).extremePoints ℝ
  have fin : V.Finite := (finite_cloud p s).subset extremePoints_convexHull_subset
  have eq : convexHull ℝ V = convexHull ℝ X := by
    have h := closure_convexHull_extremePoints ((finite_cloud p s).isCompact_convexHull ℝ)
      (convex_convexHull ℝ X)
    rwa [(fin.isCompact_convexHull ℝ).isClosed.closure_eq] at h
  have hm : point p s ∈ convexHull ℝ V := by
    rw [eq]
    exact subset_convexHull ℝ X ⟨s,rfl,rfl⟩
  let S := Caratheodory.minCardFinsetOfMemConvexHull hm
  have hsub : (S : Set (Axis m → ℝ)) ⊆ V :=
    Caratheodory.minCardFinsetOfMemConvexHull_subseteq hm
  have hc : Fintype.card S ≤ m+2 := by
    have hb := (Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hm).card_le_finrank_succ
    have hb' := hb.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa [Axis,S,Module.finrank_pi] using hb'
  obtain ⟨w,hw,hs,hv⟩ := Finset.mem_convexHull'.mp
    (Caratheodory.mem_minCardFinsetOfMemConvexHull hm)
  let e := (Fintype.equivFin S).symm
  choose a ha hg hp using fun j => vertex p L cover (s := s) (hsub (e j).property)
  refine ⟨_,a,fun j => w (e j),hc,fun j => ⟨ha j,hg j⟩,
    fun j => hw _ (e j).property,?_,?_⟩
  · rw [Equiv.sum_comp e (fun j : S => w j.val), Finset.sum_coe_sort]
    exact hs
  · intro i
    change ∑ j, w (e j).val * point p (a j) i = point p s i
    simp only [hp]
    rw [Equiv.sum_comp e (fun j : S => w j.val * j.val i), Finset.sum_coe_sort S (fun z => w z * z i)]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hv i

/-- Replace k+1 identical rolls by k copies of at most m+2 selected patterns
and one legal residual roll, preserving every output and the unused width. -/
theorem redistribute (cover : Covers p L) (s : p.Roll) (k : ℕ) :
    ∃ (n : ℕ) (a : Fin n → p.Roll) (b : Fin n → ℕ) (r : p.Roll),
      n ≤ m+2 ∧ (∀ j, a j ∈ L) ∧ ∑ j, b j = k ∧
      ∀ i, (∑ j, b j * vec p (a j) i) + vec p r i = (k+1) * vec p s i := by
  obtain ⟨n,a,w,hn,ha,hw,hs,hx⟩ := combination p L cover s
  obtain ⟨b,hb,hh⟩ := round_weights w hw hs k
  have hl (i : Axis m) : (∑ j, b j * vec p (a j) i) ≤ (k+1) * vec p s i := by
    let A := group p s i
    have hbox (j : Fin n) : lo (m+2) A ≤ vec p (a j) i ∧
        vec p (a j) i ≤ lo (m+2) A + (span A - 1) := by
      have hf := range_key (d := m+2) (by omega) (vec p (a j) i)
      have e : key (m+2) (vec p (a j) i) = A := congrFun (ha j).2 i
      rw [e] at hf
      exact ⟨hf.1,hf.2.1⟩
    have hr := range_key (d := m+2) (by omega) (vec p s i)
    have hbound : n * (span A - 1) ≤ vec p s i :=
      (Nat.mul_le_mul_right _ hn).trans (hr.2.2.trans hr.1)
    rw [Nat.succ_mul]
    exact (hh _ _ _ _ hbox (hx i)).trans (Nat.add_le_add_left hbound _)
  obtain ⟨r,hr⟩ := remainder p s a b hb hl
  exact ⟨n,a,b,r,hn,fun j => (ha j).1,hb,hr⟩

theorem normalize (cover : Covers p L) (t : p.Table) :
    ∃ (a : p.Table) (r : p.Plan),
      a.length ≤ (m+2) * t.length ∧ r.length ≤ t.length ∧
      (∀ e ∈ a, e.1 ∈ L) ∧
      p.countRolls (join p a r) = p.countRolls t ∧
      ∀ i, p.supplied (join p a r) i = p.supplied t i := by
  induction t with
  | nil => exact ⟨[],[],by simp,le_rfl,by simp,rfl,fun _ => rfl⟩
  | cons e t ih =>
    obtain ⟨a,r,hl,hr,ha,hc,hs⟩ := ih
    obtain ⟨s,k⟩ := e
    rw [cost_join] at hc
    simp only [supply_join] at hs
    cases k with
    | zero =>
      refine ⟨a,r,?_,?_,ha,?_,?_⟩
      · rw [List.length_cons,Nat.mul_succ]; omega
      · rw [List.length_cons]; omega
      · rw [cost_join,hc]; simp [countRolls]
      · intro i
        rw [supply_join,hs i]
        simp [supplied]
    | succ k =>
      obtain ⟨n,x,b,y,hn,hx,hb,hy⟩ := redistribute p L cover s k
      let q := List.ofFn (fun j => (x j,b j))
      refine ⟨q ++ a, y :: r, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append,List.length_cons,Nat.mul_succ]
        simp only [q,List.length_ofFn]
        omega
      · simpa using hr
      · intro e he
        rcases List.mem_append.mp he with he|he
        · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
          exact hx j
        · exact ha e he
      · rw [cost_join]
        have hq : p.countRolls q = k := by
          simpa [countRolls,q,List.map_ofFn,Function.comp_def,List.sum_ofFn] using hb
        simp only [countRolls, List.map_append, List.sum_append, List.length_cons,
          List.map_cons,List.sum_cons] at hc hq ⊢
        omega
      · intro i
        rw [supply_join]
        have hq : p.supplied q i + y.val i = (k+1) * s.val i := by
          simpa [supplied,q,List.map_ofFn,Function.comp_def,List.sum_ofFn,vec,
            Nat.mul_comm] using hy (some i)
        have hh := hs i
        simp only [supplied, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons] at hh hq ⊢
        rw [Nat.mul_comm (s.val i)]
        omega

/-- Arbitrary integer instances, including empty demand. Only selected
patterns get multiplicity variables. All other rolls can be listed singly. -/
theorem optimal_form (cover : Covers p L) :
    ∃ (t : p.Table) (u : p.Plan),
      t.length ≤ (m+2) * 2^m ∧ u.length ≤ 2^m ∧
      (∀ e ∈ t, e.1 ∈ L) ∧
      ExactDemand p.demand (p.tableUsage (join p t u)) ∧
      (p.tableUsage (join p t u)).IsOptimal p.demand := by
  obtain ⟨a,hv,hl,ho⟩ := p.sparse_witness
  obtain ⟨t,u,ht,hu,ha,hc,hs⟩ := normalize p L cover a
  have len := hl.trans p.rowLimit_parity
  have he : ExactDemand p.demand (p.tableUsage (join p t u)) := by
    apply (p.table_exact _).mpr
    intro i
    exact (hs i).trans ((p.table_exact a).mp ((p.valid_iff _).mp hv).2 i)
  refine ⟨t,u,ht.trans (Nat.mul_le_mul_left _ len),hu.trans len,ha,he,
    he.feasible,fun z hz => ?_⟩
  rw [p.table_objective,hc,← p.table_objective]
  exact ho.2 z hz

end CuttingStockProblem.Cells820.Transfer
