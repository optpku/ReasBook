/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_3_2.ch4_sec4_3_2_remark_4_12
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_24.Equality

/-! (4.7) as a rational maximization query. List the source, sink and
all arc ends as balance rows. Repeated rows are harmless. Isolated vertex
labels never need to be enumerated. -/
namespace Path412
open ChapterOneCheck ChapterOneCheck.LP LPCalls Matrix EncodingSize

structure Net where
  n : ℕ
  m : ℕ
  s : Fin n
  t : Fin n
  tail : Fin m → Fin n
  head : Fin m → Fin n
  len : Fin m → ℚ

variable (d : Net)
abbrev Mask (d : Net) := Vector Bool d.m
def blank := Vector.replicate d.m false

def bits := d.n.size + d.m.size + 3 + (2+d.m+d.m)*(d.n.size+1) + rationalVector d.len

noncomputable def graph : ShortestPathLinearProgram (Fin d.n) (Fin d.m) :=
  ⟨d.tail,d.head,d.s,d.t,rv d.len⟩

def vertices := Fin.append ![d.s,d.t] (Fin.append d.tail d.head)
def inc (v : Fin d.n) (a : Fin d.m) : ℚ :=
  (if d.head a = v then 1 else 0) - (if d.tail a = v then 1 else 0)
def demand (v : Fin d.n) : ℚ :=
  (if v = d.t then 1 else 0) - (if v = d.s then 1 else 0)

def balance : System d.m :=
  ⟨2+(d.m+d.m), fun i => inc d (vertices d i),fun i => demand d (vertices d i)⟩

def lock (u : Mask d) : System d.m :=
  ⟨d.m,diagonal fun a => if u.get a then 1 else 0,0⟩

def query (u : Mask d) : Query :=
  ⟨d.m,stack (equations (balance d)) (stack (nonneg d.m) (lock d u)), -d.len⟩

lemma income (x : Fin d.m → ℝ) (v : Fin d.n) :
    (∑ a, (inc d v a : ℝ) * x a) = incoming_flow d.head x v - outgoing_flow d.tail x v := by
  classical
  have cast (b : Prop) [Decidable b] : ((if b then 1 else 0 : ℚ) : ℝ) = if b then 1 else 0 := by split <;> simp
  simp [inc,sub_mul,Finset.sum_sub_distrib,incoming_flow,outgoing_flow,Finset.sum_filter,
    cast,ite_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;> split <;> simp_all

lemma at_vertex (x : Fin d.m → ℝ) (i : Fin (2+(d.m+d.m))) :
    (rm (balance d).A *ᵥ x) i =
      incoming_flow d.head x (vertices d i) - outgoing_flow d.tail x (vertices d i) :=
  income d x (vertices d i)

lemma all_vertices (x : Fin d.m → ℝ) :
    rm (balance d).A *ᵥ x = rv (balance d).b ↔ ∀ v,
      incoming_flow d.head x v - outgoing_flow d.tail x v = (demand d v : ℝ) := by
  constructor
  · intro e v
    by_cases h : ∃ i, vertices d i = v
    · obtain ⟨i,rfl⟩ := h
      rw [← at_vertex,e]; rfl
    push Not at h
    have hs : d.s ≠ v := by simpa [vertices] using h ((0 : Fin 2).castAdd (d.m+d.m))
    have ht : d.t ≠ v := by simpa [vertices] using h ((1 : Fin 2).castAdd (d.m+d.m))
    have ho (a : Fin d.m) : d.tail a ≠ v := by
      simpa only [vertices,Fin.append_left,Fin.append_right] using h (Fin.natAdd 2 (a.castAdd d.m))
    have hi (a : Fin d.m) : d.head a ≠ v := by
      simpa only [vertices,Fin.append_left,Fin.append_right] using h (Fin.natAdd 2 (Fin.natAdd d.m a))
    rw [← income]
    simp [inc,ho,hi,demand,hs.symm,ht.symm]
  · intro h
    exact funext fun i => (at_vertex d x i).trans (h _)

lemma flow (hst : d.s ≠ d.t) (x : Fin d.m → ℝ) :
    (rm (balance d).A *ᵥ x = rv (balance d).b ∧ 0 ≤ x) ↔ (graph d).IsFeasible x := by
  rw [all_vertices]
  constructor
  · rintro ⟨h,hx⟩
    refine ⟨⟨hx,?_⟩,?_⟩
    · intro v hs ht
      exact sub_eq_zero.mp (by simpa [demand,show v ≠ d.s from hs,show v ≠ d.t from ht] using h v)
    · have e := h d.s
      rw [show demand d d.s = -1 by simp [demand,hst],Rat.cast_neg,Rat.cast_one] at e
      change outgoing_flow d.tail x d.s - incoming_flow d.head x d.s = 1
      linarith
  · rintro ⟨h,v⟩
    refine ⟨?_,h.nonneg⟩
    intro w
    by_cases hs : w = d.s
    · subst w
      change outgoing_flow d.tail x d.s - incoming_flow d.head x d.s = 1 at v
      rw [show demand d d.s = -1 by simp [demand,hst],Rat.cast_neg,Rat.cast_one]; linarith
    by_cases ht : w = d.t
    · subst w
      have t : incoming_flow d.head x d.t - outgoing_flow d.tail x d.t = 1 :=
        (st_flow_value_eq_sink_balance h).symm.trans v
      simpa [demand,hs] using t
    rw [show incoming_flow d.head x w = outgoing_flow d.tail x w from h.conservation w hs ht]
    simp [demand,hs,ht]

lemma lock_spec (u : Mask d) (x : Fin d.m → ℝ) :
    Sat (lock d u) x ↔ ∀ a, u.get a = true → x a ≤ 0 := by
  let a : Fin d.m → ℚ := fun i => if u.get i then 1 else 0
  change rm (diagonal a) *ᵥ x ≤ rv (0 : Fin d.m → ℚ) ↔ _
  have e : rm (diagonal a) = diagonal fun i => (a i : ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [rm,h]
  rw [e]
  simp only [Pi.le_def,mulVec_diagonal]
  constructor
  · intro h i hi
    simpa [hi,rv,a] using h i
  · intro h i
    by_cases hi : u.get i = true
    · simpa [hi,rv,a] using h i hi
    · simp [hi,rv,a]

theorem region_iff (hst : d.s ≠ d.t) (u : Mask d) (x : Fin d.m → ℝ) :
    x ∈ region (query d u).sys ↔
      (graph d).IsFeasible x ∧ ∀ a, u.get a = true → x a ≤ 0 := by
  change Sat (stack _ _) x ↔ _
  have e : Sat (nonneg d.m) x ↔ 0 ≤ x := by
    have h : rm (-(1 : Matrix (Fin d.m) (Fin d.m) ℚ)) = -1 := by
      ext i j; simp [rm,Matrix.one_apply]; split <;> norm_num
    change rm (-(1 : Matrix (Fin d.m) (Fin d.m) ℚ)) *ᵥ x ≤ rv (0 : Fin d.m → ℚ) ↔ _
    rw [h,neg_mulVec,one_mulVec,show rv (0 : Fin d.m → ℚ) = 0 by ext; simp [rv],neg_nonpos]
  rw [stack_spec,eq_spec,stack_spec,e,lock_spec,← and_assoc,flow d hst]

theorem value_eq (u : Mask d) (x : Fin d.m → ℝ) :
    value (query d u) x = -(graph d).objective x := by
  simp [value,query,rv,dotProduct,ShortestPathLinearProgram.objective,graph,Finset.sum_neg_distrib]
  rfl

end Path412
