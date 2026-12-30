/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib.Order.PiLex
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Order.Group.PiLex

/-! Exercise 5.11. A dictionary records the full solution (including x₀)
and directions for increasing each nonbasic column by one. Thus the basic
entries of a direction are the negatives of the coefficients in (5.28).
The column set includes every slack of (5.27). -/
namespace LexSimplex511
abbrev Ix (n : ℕ) := Fin (n+1)
abbrev Vec (F : Type*) (n : ℕ) := Ix n → F
structure Dict (F : Type*) (n : ℕ) where
  N : Finset (Ix n)
  b : Vec F n
  d : Ix n → Vec F n

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}
variable {S : Set (Vec F n)} {D : Dict F n} {i j : Ix n}

def feasible (S : Set (Vec F n)) := {x ∈ S | ∀ i, i ≠ 0 → 0 ≤ x i}
def Dict.eval (D : Dict F n) (z : Vec F n) : Vec F n :=
  D.b + ∑ j, z j • D.d j

/-- A tableau solves the equalities S with arbitrary values for the
nonbasic variables. The zero columns are included for uniform indexing. -/
structure Basis (S : Set (Vec F n)) (D : Dict F n) : Prop where
  objective : 0 ∉ D.N
  zero : ∀ j ∈ D.N, D.b j = 0
  inactive : ∀ j ∉ D.N, D.d j = 0
  unit : ∀ j ∈ D.N, ∀ k, D.d k j = if k = j then 1 else 0
  image : ∀ z, D.eval z ∈ S
  fixed : ∀ x ∈ S, D.eval x = x

def LexBasis (S : Set (Vec F n)) (D : Dict F n) : Prop :=
  Basis S D ∧ D.b ∈ feasible S ∧ ∀ j ∈ D.N, ∃ i < j, D.d j i < 0 ∧
    ∀ k < i, D.d j k = 0

omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] lemma eval_zero (D : Dict F n) : D.eval 0 = D.b := by simp [Dict.eval]
omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma eval_apply (D : Dict F n) (z : Vec F n) (i) :
    D.eval z i = D.b i + ∑ j, z j * D.d j i := by
  simp [Dict.eval,Finset.sum_apply]
omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma Basis.coords (h : Basis S D) (z : Vec F n) (hi : i ∈ D.N) :
    D.eval z i = z i := by
  rw [eval_apply,h.zero i hi]
  simp [h.unit i hi]

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma eval_move (D : Dict F n) (z : Vec F n) (j : Ix n) (a : F) :
    D.eval (z + Pi.single j a) = D.eval z + a • D.d j := by
  simp [Dict.eval,Pi.single_apply,add_smul,Finset.sum_add_distrib,ite_smul,add_assoc]

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma Basis.move (h : Basis S D) {x : Vec F n} (hx : x ∈ S) (j : Ix n) (a : F) :
    x + a • D.d j ∈ S := by
  have e := h.image (x + Pi.single j a)
  rw [eval_move D x j a,h.fixed _ hx] at e
  exact e

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma Basis.agree (h : Basis S D) {x y : Vec F n}
    (eq : ∀ j ∈ D.N, x j = y j) : D.eval x = D.eval y := by
  unfold Dict.eval
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j ∈ D.N
  · rw [eq _ e]
  simp [h.inactive _ e]

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma Basis.unique {E : Dict F n} (h : Basis S D) (g : Basis S E)
    (e : D.N = E.N) : D = E := by
  have eq (z : Vec F n) : D.eval z = E.eval z := by
    have a : D.eval (E.eval z) = D.eval z := h.agree fun j hj =>
      g.coords z (e ▸ hj)
    rw [h.fixed _ (g.image z)] at a
    exact a.symm
  have b : D.b = E.b := by simpa using eq 0
  have d : D.d = E.d := by
    funext j
    have a := eq (0 + Pi.single j 1)
    rw [eval_move D,eval_move E] at a
    simpa [b] using a
  cases D; cases E; congr

/-- Coordinatewise induction. A direction with a nonzero entry earlier
than the first changed coordinate must have zero weight. -/
lemma LexBasis.coord (h : LexBasis S D) {x : Vec F n} (hx : x ∈ feasible S)
    (i : Ix n) (he : ∀ k < i, x k = D.b k) : x i ≤ D.b i := by
  have neg (k : Ix n) (hk : k ≤ i) : ∀ j, x j * D.d j k ≤ 0 := by
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      intro j
      by_cases m : j ∈ D.N
      · have p := hx.2 j (fun e => h.1.objective (e ▸ m))
        obtain ⟨l,_,a,b⟩ := h.2.2 j m
        rcases lt_trichotomy k l with lt|rfl|gt
        · simp [b k lt]
        · exact mul_nonpos_of_nonneg_of_nonpos p a.le
        have s := eval_apply D x l
        rw [h.1.fixed x hx.1,he l (gt.trans_le hk)] at s
        have z := (Finset.sum_eq_zero_iff_of_nonpos
          (fun q _ => ih l gt (gt.le.trans hk) q)).mp
          (show ∑ q, x q * D.d q l = 0 by linarith) j (Finset.mem_univ _)
        rw [(mul_eq_zero.mp z).resolve_right a.ne,zero_mul]
      simp [h.1.inactive _ m]
  have s := eval_apply D x i
  rw [h.1.fixed x hx.1] at s
  exact s.le.trans (add_le_of_nonpos_right (Finset.sum_nonpos fun j _ => neg i le_rfl j))

theorem exercise_5_11_greatest (h : LexBasis S D) :
    IsGreatest (toLex '' feasible S) (toLex D.b) := by
  refine ⟨⟨_,h.2.1,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  by_contra! gt
  obtain ⟨i,he,p⟩ := gt
  exact p.not_ge (h.coord hx i (fun k hk => (he _ hk).symm))

/-- Enter j, leave i. All columns are recomputed by the pivot row. -/
def pivot (D : Dict F n) (j i : Ix n) : Dict F n where
  N := insert i (D.N.erase j)
  b := D.b + (-D.b i / D.d j i) • D.d j
  d k := D.d k + (((if k = i then 1 else 0) - D.d k i) / D.d j i) • D.d j

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma eval_pivot (D : Dict F n) (j i : Ix n) (x : Vec F n) :
    (pivot D j i).eval x = D.eval x + ((x i - D.eval x i)/D.d j i) • D.d j := by
  funext k
  rw [eval_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,eval_apply,eval_apply]
  simp only [pivot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
  simp_rw [← mul_assoc,← mul_div_assoc,mul_sub]
  rw [← Finset.sum_mul,← Finset.sum_div,Finset.sum_sub_distrib]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

lemma Basis.pivot (h : Basis S D) (m : j ∈ D.N) (nz : i ≠ 0) (neg : D.d j i < 0) :
    Basis S (LexSimplex511.pivot D j i) := by
  have out : i ∉ D.N := by
    intro hi
    rw [h.unit _ hi] at neg
    split at neg <;> norm_num at neg
  have ne : j ≠ i := by rintro rfl; contradiction
  constructor
  · simp [LexSimplex511.pivot,nz.symm,h.objective]
  · intro k hk
    simp only [LexSimplex511.pivot,Finset.mem_insert,Finset.mem_erase] at hk
    rcases hk with rfl|⟨e,r⟩
    · simp [LexSimplex511.pivot,div_mul_cancel₀ _ neg.ne]
    simp [LexSimplex511.pivot,h.zero k r,h.unit k r,e.symm]
  · intro k hk
    simp only [LexSimplex511.pivot,Finset.mem_insert,Finset.mem_erase] at hk
    by_cases e : k = j
    · subst k
      simp [LexSimplex511.pivot,ne,neg.ne]
    have l : k ≠ i := fun a => hk (Or.inl a)
    have t : k ∉ D.N := fun a => hk (Or.inr ⟨e,a⟩)
    simp [LexSimplex511.pivot,h.inactive k t,l]
  · intro k hk l
    simp only [LexSimplex511.pivot,Finset.mem_insert,Finset.mem_erase] at hk
    rcases hk with rfl|⟨e,r⟩
    · simp [LexSimplex511.pivot,div_mul_cancel₀ _ neg.ne]
    simp [LexSimplex511.pivot,h.unit k r,e.symm]
  · intro z
    rw [eval_pivot]
    exact h.move (h.image z) _ _
  intro x hx
  rw [eval_pivot,h.fixed _ hx]
  simp


/-- Perturb the initial basic coordinates by a common positive infinitesimal,
then use a distinct smaller one in every coordinate. The first component
is always the unperturbed value. -/
abbrev Eps (n : ℕ) := Fin (n+3)
abbrev Row (F : Type*) (n : ℕ) := Eps n → F
def shift (A : Finset (Ix n)) (r : Eps n) (k : Ix n) : F :=
  if r.val = 0 then 0 else if r.val = 1 then (if k ∈ A then 0 else 1)
  else if r.val = k.val+2 then 1 else 0

def rhs (A : Finset (Ix n)) (D : Dict F n) (i : Ix n) : Row F n :=
  fun r => D.eval (-(shift A r)) i + shift A r i
def perturbed (A : Finset (Ix n)) (D : Dict F n) : Prop :=
  ∀ i, i ≠ 0 → 0 ≤ toLex (rhs A D i)

variable {A : Finset (Ix n)}
omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma rhs_zero (A : Finset (Ix n)) (D : Dict F n) (i) : rhs A D i 0 = D.b i := by
  have z : (shift A (0 : Eps n) : Vec F n) = 0 := by ext k; simp [shift]
  simp [rhs,z]

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma nonbasic_rhs (h : Basis S D) (m : i ∈ D.N) (A : Finset (Ix n)) :
    rhs A D i = 0 := by
  ext k
  simp [rhs,h.coords _ m]

lemma start (h : Basis S D) (feas : D.b ∈ feasible S) : perturbed D.N D := by
  intro i hi
  by_cases m : i ∈ D.N
  · rw [nonbasic_rhs h m]; exact le_rfl
  apply le_of_lt
  rcases (feas.2 i hi).eq_or_lt with z|p
  · have e : D.eval (-(shift D.N (1 : Eps n))) = D.eval 0 :=
      h.agree fun j hj => by simp [shift,hj]
    refine ⟨1,?_,?_⟩
    · intro r hr
      have a : r = 0 := Fin.ext (show r.val = 0 by change r.val < 1 at hr; omega)
      change 0 = rhs D.N D i r
      rw [a,rhs_zero,z]
    · change 0 < rhs D.N D i 1
      unfold rhs
      rw [e,eval_zero,← z]
      simp [shift,m]
  refine ⟨0,fun k hk => (not_lt_of_ge (Fin.zero_le k) hk).elim,?_⟩
  change 0 < rhs D.N D i 0
  rwa [rhs_zero]

omit [IsStrictOrderedRing F] in
lemma recover (h : Basis S D) (pe : perturbed A D) : D.b ∈ feasible S := by
  refine ⟨by simpa using h.image 0,?_⟩
  intro i hi
  by_contra! neg
  exact (pe i hi).not_gt ⟨0,fun k hk => (not_lt_of_ge (Fin.zero_le k) hk).elim,
    show rhs A D i 0 < 0 by rwa [rhs_zero]⟩

lemma strict_rhs (h : Basis S D) (pe : perturbed A D) (nz : i ≠ 0) (out : i ∉ D.N) :
    0 < toLex (rhs A D i) := by
  apply lt_of_le_of_ne (pe _ nz)
  intro e
  have z : rhs A D i = 0 := toLex.injective e.symm
  have b : D.b i = 0 := by rw [← rhs_zero A,z]; rfl
  let r : Eps n := ⟨i.val+2,by omega⟩
  have eq : D.eval (-(shift A r)) = D.eval 0 := by
    apply h.agree
    intro j hj
    have ne : i.val ≠ j.val := fun e => out (Fin.ext e ▸ hj)
    simp [shift,r,ne]
  have p := congrFun z r
  change D.eval (-(shift A r)) i + shift A r i = 0 at p
  rw [eq,eval_zero,b] at p
  simp [shift,r] at p

lemma scale_pos {a : F} (ha : 0 < a) {x : Row F n} (p : 0 < toLex x) :
    0 < toLex (a • x) := by
  obtain ⟨i,e,v⟩ := p
  refine ⟨i,fun k hk => ?_,mul_pos ha v⟩
  change 0 = a * x k
  rw [← show (0 : F) = x k from e _ hk,mul_zero]

lemma scale_le {a : F} (ha : 0 < a) {x y : Row F n} (p : toLex x ≤ toLex y) :
    toLex (a • x) ≤ toLex (a • y) := by
  rcases p.eq_or_lt with h|⟨i,e,v⟩
  · rw [toLex.injective h]
  exact le_of_lt ⟨i,fun k hk => congrArg (a * ·) (e _ hk),mul_lt_mul_of_pos_left v ha⟩

def ratio (A : Finset (Ix n)) (D : Dict F n) (j i : Ix n) : Row F n :=
  (-D.d j i)⁻¹ • rhs A D i

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma pivot_rhs (A : Finset (Ix n)) (D : Dict F n) (j i k) :
    rhs A (pivot D j i) k = rhs A D k + D.d j k • ratio A D j i := by
  funext r
  simp only [rhs,ratio,eval_pivot,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
  ring

lemma leave_out (h : Basis S D) (neg : D.d j i < 0) : i ∉ D.N := by
  intro m
  rw [h.unit _ m] at neg
  split at neg <;> norm_num at neg

lemma feasible_pivot (h : Basis S D) (p : perturbed A D) (nz : i ≠ 0)
    (neg : D.d j i < 0) (min : ∀ k, k ≠ 0 → D.d j k < 0 →
      toLex (ratio A D j i) ≤ toLex (ratio A D j k)) :
    perturbed A (pivot D j i) := by
  intro k hk
  rw [pivot_rhs,toLex_add]
  rcases lt_trichotomy (D.d j k) 0 with negk|eq|pos
  · have b := scale_le (neg_pos.mpr negk) (min k hk negk)
    have eq : (-D.d j k) • ratio A D j k = rhs A D k := by
      rw [ratio,smul_inv_smul₀ (neg_pos.mpr negk).ne']
    rw [eq,neg_smul,toLex_neg] at b
    exact neg_le_iff_add_nonneg.mp b
  · simpa [eq] using p k hk
  exact add_nonneg (p k hk) (scale_pos pos (scale_pos (inv_pos.mpr (neg_pos.mpr neg))
    (strict_rhs h p nz (leave_out h neg)))).le


/-- A finite test for a lexicographically improving edge. -/
def improves (v : Vec F n) := ∃ i, 0 < v i ∧ ∀ k, k < i → v k = 0
instance (v : Vec F n) : Decidable (improves v) := by unfold improves; infer_instance
def enter (D : Dict F n) := D.N.filter fun j => improves (D.d j)
def eligible (D : Dict F n) (j : Ix n) :=
  Finset.univ.filter fun k => k ≠ 0 ∧ D.d j k < 0

/-- Finite comparison of the perturbed ratios for the actual computation. -/
def before (x y : Row F n) :=
  ¬ ∃ i, y i < x i ∧ ∀ k, k < i → y k = x k
instance (x y : Row F n) : Decidable (before x y) := by unfold before; infer_instance
omit [Field F] [IsStrictOrderedRing F] in
lemma before_iff {x y : Row F n} : before x y ↔ toLex x ≤ toLex y := by
  rw [← not_lt]
  exact not_congr ⟨fun ⟨i,p,e⟩ => ⟨i,e,p⟩,fun ⟨i,e,p⟩ => ⟨i,p,e⟩⟩

def winners (A : Finset (Ix n)) (D : Dict F n) (j : Ix n) :=
  (eligible D j).filter fun i => ∀ k, k ∈ eligible D j →
    before (ratio A D j i) (ratio A D j k)
def pick (s : Finset (Ix n)) := if e : s.Nonempty then s.min' e else 0
lemma picked {s : Finset (Ix n)} (h : s.Nonempty) : pick s ∈ s := by
  rw [pick,dif_pos h]
  exact s.min'_mem h

lemma terminal (h : Basis S D) (p : perturbed A D) (none : ¬ (enter D).Nonempty) :
    LexBasis S D := by
  refine ⟨h,recover h p,?_⟩
  intro j m
  let s := Finset.univ.filter fun k => D.d j k ≠ 0
  have mj : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [h.unit j m]⟩
  have nn : s.Nonempty := ⟨j,mj⟩
  let i := s.min' nn
  have mi : i ∈ s := s.min'_mem nn
  have a : i ≤ j := s.min'_le _ mj
  have e : ∀ k < i, D.d j k = 0 := by
    intro k hk
    by_contra nz
    exact hk.not_ge (s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩))
  have neg : D.d j i < 0 := by
    rcases lt_or_gt_of_ne (Finset.mem_filter.mp mi).2 with l|r
    · exact l
    exact (none ⟨j,Finset.mem_filter.mpr ⟨m,i,r,e⟩⟩).elim
  exact ⟨i,lt_of_le_of_ne a (fun he => leave_out h neg (he.symm ▸ m)),neg,e⟩

lemma can_leave (h : Basis S D) (opt : ∃ E, LexBasis S E)
    (im : improves (D.d j)) : (eligible D j).Nonempty := by
  obtain ⟨E,g⟩ := opt
  by_contra no
  have r : E.b + (1:F) • D.d j ∈ feasible S := by
    refine ⟨h.move g.2.1.1 _ _,?_⟩
    intro k hk
    have nn : 0 ≤ D.d j k := le_of_not_gt (fun e => no
      ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,e⟩⟩)
    simpa using add_nonneg (g.2.1.2 k hk) nn
  have le := (exercise_5_11_greatest g).2 (Set.mem_image_of_mem _ r)
  obtain ⟨i,v,e⟩ := im
  apply le.not_gt
  rw [one_smul]
  exact ⟨i,fun k hk => by simp [e k hk],by simpa using v⟩

def score (A : Finset (Ix n)) (D : Dict F n) :=
  toLex (fun k => toLex (rhs A D k))

def next (A : Finset (Ix n)) (D : Dict F n) :=
  pivot D (pick (enter D)) (pick (winners A D (pick (enter D))))

theorem step_ok (h : Basis S D) (p : perturbed A D) (opt : ∃ E, LexBasis S E)
    (go : (enter D).Nonempty) :
    Basis S (next A D) ∧ perturbed A (next A D) ∧ score A D < score A (next A D) := by
  let j := pick (enter D)
  let i := pick (winners A D j)
  have mem : j ∈ enter D := picked go
  obtain ⟨m,im⟩ := Finset.mem_filter.mp mem
  have ne := can_leave h opt im
  obtain ⟨k,hk,le⟩ := Finset.exists_min_image (eligible D j)
    (fun l => toLex (ratio A D j l)) ne
  have win : i ∈ winners A D j :=
    picked ⟨k,Finset.mem_filter.mpr ⟨hk,fun l hl => before_iff.mpr (le l hl)⟩⟩
  obtain ⟨mi,lt⟩ := Finset.mem_filter.mp win
  obtain ⟨nz,neg⟩ := (Finset.mem_filter.mp mi).2
  refine ⟨h.pivot m nz neg,feasible_pivot h p nz neg (fun l l0 lp =>
      before_iff.mp (lt l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l0,lp⟩))),?_⟩
  obtain ⟨a,pos,eq⟩ := im
  refine ⟨a,fun r hr => ?_,?_⟩
  · change toLex (rhs A D r) = toLex (rhs A (pivot D j i) r)
    rw [pivot_rhs,eq _ hr,zero_smul,add_zero]
  change toLex (rhs A D a) < toLex (rhs A (pivot D j i) a)
  rw [pivot_rhs,toLex_add]
  exact lt_add_of_pos_right _ (scale_pos pos (scale_pos (inv_pos.mpr (neg_pos.mpr neg))
    (strict_rhs h p nz (leave_out h neg))))

/-- The ordinary primal simplex pivot with the lexicographic ratio rule.
Fuel counts possible subsets of nonbasic columns. It never enumerates
bases to find an optimum. -/
def run (A : Finset (Ix n)) : ℕ → Dict F n → Dict F n
  | 0,D => D
  | t+1,D => if (enter D).Nonempty then run A t (next A D) else D

def simplex (D : Dict F n) := run D.N (2^(n+1)) D

lemma run_ok (opt : ∃ E, LexBasis S E) (t : ℕ) (h : Basis S D) (p : perturbed A D)
    (T : Finset (Finset (Ix n))) (card : T.card ≤ t)
    (keep : ∀ E, Basis S E → score A D ≤ score A E → E.N ∈ T) :
    LexBasis S (run A t D) := by
  induction t generalizing D T with
  | zero =>
    have := Finset.card_pos.mpr (show T.Nonempty from ⟨_,keep D h le_rfl⟩)
    omega
  | succ t ih =>
    rw [run]
    split_ifs with go
    · obtain ⟨basis,feas,inc⟩ := step_ok h p opt go
      refine ih basis feas (T.erase D.N) ?_ ?_
      · rw [Finset.card_erase_of_mem (keep D h le_rfl)]
        omega
      intro E g le
      have lt := inc.trans_le le
      exact Finset.mem_erase.mpr ⟨fun e => lt.ne (congrArg (score A) (h.unique g e.symm)),
        keep _ g lt.le⟩
    exact terminal h p go

theorem exercise_5_11_simplex (h : Basis S D) (feas : D.b ∈ feasible S)
    (opt : ∃ E, LexBasis S E) :
    LexBasis S (simplex D) ∧ IsGreatest (toLex '' feasible S) (toLex (simplex D).b) := by
  have e : LexBasis S (simplex D) := run_ok opt _ h (start h feas)
    Finset.univ (by simp [Ix,Fintype.card_finset]) (fun _ _ _ => Finset.mem_univ _)
  exact ⟨e,exercise_5_11_greatest e⟩

end LexSimplex511

namespace LexSimplex511
open Matrix
variable {F : Type*} [Field F] {n m : ℕ}

/-- Scatter basic coordinates back into the full column list. The objective
equation is included in P with x₀ among the basic columns. -/
def inclusion (J : Fin m ↪ Ix n) : Matrix (Ix n) (Fin m) F :=
  Matrix.of fun i r => if i = J r then 1 else 0

noncomputable def matrixDict (P : Matrix (Fin m) (Ix n) F) (b : Fin m → F)
    (J : Fin m ↪ Ix n) : Dict F n :=
  let W := inclusion J * (P.submatrix id J)⁻¹
  ⟨(Finset.univ.image J)ᶜ,W *ᵥ b,fun j i => (if i = j then 1 else 0) - (W * P) i j⟩

theorem matrix_basis (P : Matrix (Fin m) (Ix n) F) (b : Fin m → F)
    (J : Fin m ↪ Ix n) (ho : 0 ∈ Set.range J) (inv : IsUnit (P.submatrix id J).det) :
    Basis {x | P *ᵥ x = b} (matrixDict P b J) := by
  let R := P.submatrix id J
  let W := inclusion J * R⁻¹
  have hw : P * W = 1 := by
    have h : P * inclusion J = R := by ext i r; simp [Matrix.mul_apply,inclusion,R]
    rw [← Matrix.mul_assoc,h,Matrix.mul_nonsing_inv _ inv]
  have hd : (W * P).submatrix id J = inclusion J := by
    change inclusion (F := F) J * R⁻¹ * R = _
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ inv,Matrix.mul_one]
  have outside (j : Ix n) (hj : j ∈ (matrixDict P b J).N) (r : Fin m) : W j r = 0 := by
    have h : ∀ k, J k ≠ j := by simpa [matrixDict] using hj
    simp [W,Matrix.mul_apply,inclusion,fun k => (h k).symm]
  have ev (z : Vec F n) : (matrixDict P b J).eval z = W *ᵥ b + (z - W *ᵥ (P *ᵥ z)) := by
    rw [Matrix.mulVec_mulVec]
    ext i
    simp only [Dict.eval,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (W *ᵥ b) i + ∑ j, z j * ((if i = j then 1 else 0) - (W * P) i j) = _
    simp [Matrix.mulVec,dotProduct,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_comm]
  constructor
  · simpa [matrixDict,Set.mem_range] using ho
  · intro j hj
    change (W *ᵥ b) j = 0
    simp [Matrix.mulVec,dotProduct,outside j hj]
  · intro j hj
    obtain ⟨r,rfl⟩ := (show ∃ k, J k = j by simpa [matrixDict] using hj)
    ext i
    have h : (W * P) i (J r) = (if i = J r then 1 else 0) :=
      congrArg (fun M => M i r) hd
    change (if i = J r then 1 else 0) - (W * P) i (J r) = 0
    exact sub_eq_zero.mpr h.symm
  · intro j hj k
    change (if j = k then 1 else 0) - (W * P) j k = _
    simp [Matrix.mul_apply,outside j hj,eq_comm]
  · intro z
    change P *ᵥ _ = b
    rw [ev,Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_mulVec,hw,Matrix.one_mulVec,
      Matrix.mulVec_mulVec,hw,Matrix.one_mulVec,sub_self,add_zero]
  · intro x hx
    change P *ᵥ x = b at hx
    rw [ev,hx,add_sub_cancel]
end LexSimplex511

namespace LexSimplex511
open Matrix
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m n : ℕ}

/-- Direct matrix form of Exercise 5.11. P includes the objective equation.
The input basis is specified by actual indices and an invertible block.
Only primal feasibility and existence of an optimal basis are required. -/
theorem matrix_simplex (P : Matrix (Fin m) (Ix n) F) (b : Fin m → F)
    (J : Fin m ↪ Ix n) (ho : 0 ∈ Set.range J) (inv : IsUnit (P.submatrix id J).det)
    (feas : ∀ i, i ≠ 0 → 0 ≤ (matrixDict P b J).b i)
    (opt : ∃ E, LexBasis {x | P *ᵥ x = b} E) :
    let E := simplex (matrixDict P b J)
    LexBasis {x | P *ᵥ x = b} E ∧
      IsGreatest (toLex '' feasible {x | P *ᵥ x = b}) (toLex E.b) := by
  have h := matrix_basis P b J ho inv
  exact exercise_5_11_simplex h ⟨by simpa only [eval_zero] using h.image 0,feas⟩ opt
end LexSimplex511
