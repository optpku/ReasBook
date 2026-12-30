/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.GridSearch
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_6.ch7_sec7_6_theorem_7_27.Reduction

/-! The central-cut loop from §7.5 with two distinct sets.
A returned center must be in A, whereas a cut need only retain P.
We allow a closed halfspace through the center. -/
namespace Weak727
open EllipsoidCut Matrix
open FixedQuery (realVec)
open scoped Matrix
variable {n : ℕ}

def responds (A P : Set (V n)) (q : Vec n) : FixedQuery.Action n → Prop
  | .inside => realVec q ∈ A
  | .cut a _ => a ≠ 0 ∧ ∀ x ∈ P, realVec a ⬝ᵥ x ≤ realVec a ⬝ᵥ realVec q
  | _ => False

def quality (A P : Set (V n)) (c : Vec n) (k : ℕ) (E : State n) (out : Option (Vec n)) :=
  feasible A out ∧ ∀ (z : V n) (r : ℝ), 0 < r → ball z r ⊆ P → ball z r ⊆ E.carrier →
    (∀ x ∈ ball z r, improves c out x) →
      Real.log ((r^2)^n) ≤ E.potential - k * decrease n

theorem slide_spec (hn : 1 < n) {A P : Set (V n)}
    {oracle : Vec n → FixedQuery.Action n} (sep : ∀ q, responds A P q (oracle q))
    (c : Vec n) (k t : ℕ) (E : State n) {B : ℕ} (g : Grid.Good B t E) :
    quality A P c k E (Grid.slide oracle c k t E) := by
  induction k generalizing t E with
  | zero =>
    refine ⟨by simp [Grid.slide,feasible], fun z r hr _ hb _ => ?_⟩
    simp only [Nat.cast_zero,zero_mul,sub_zero]
    exact Real.log_le_log (by positivity) (det_lower g.pos hb)
  | succ k ih =>
    have h := sep E.c
    rw [Grid.slide]
    cases e : oracle E.c <;> rw [e] at h
    case inside =>
      change FixedQuery.realVec E.c ∈ A at h
      dsimp only
      split
      · rename_i hc
        refine ⟨by simpa [feasible] using h, fun z r _ _ _ hbetter => ?_⟩
        have hfalse := hbetter z (center_mem z r) E.c rfl
        simp [hc, FixedQuery.realVec, dotProduct] at hfalse
      · rename_i hc
        obtain ⟨_,_,_,hd,keep⟩ := Grid.next_spec hn t E g.pos g.floor (neg_ne_zero.mpr hc)
        obtain ⟨hf,hi⟩ := ih _ _ (g.step hn (neg_ne_zero.mpr hc))
        obtain ⟨hb,im⟩ := best_spec c E.c _ h hf
        refine ⟨hb,fun z r hr hz he hbetter => ?_⟩
        have hm := fun x hx => im x (hbetter x hx)
        have hkeep : ball z r ⊆ (Grid.next t E (-c)).carrier := by
          intro x hx
          apply keep x (he hx)
          rw [show FixedQuery.realVec (-c) = -FixedQuery.realVec c by
                ext; simp [FixedQuery.realVec],neg_dotProduct,neg_dotProduct]
          exact neg_le_neg (hm x hx).1.le
        have hr' := hi z r hr hz hkeep (fun x hx => (hm x hx).2)
        rw [Nat.cast_succ]
        linarith only [hr',hd]
    case cut a b =>
      simp only [responds] at h
      dsimp only
      split
      · rename_i ha
        exact (h.1 ha).elim
      · rename_i ha
        obtain ⟨_,_,_,hd,keep⟩ := Grid.next_spec hn t E g.pos g.floor ha
        obtain ⟨hf,hi⟩ := ih _ _ (g.step hn ha)
        refine ⟨hf, fun z r hr hz he hbetter => ?_⟩
        have hkeep : ball z r ⊆ (Grid.next t E a).carrier :=
          fun x hx => keep x (he hx) (h.2 x (hz hx))
        have hr' := hi z r hr hz hkeep hbetter
        rw [Nat.cast_succ]
        linarith only [hr',hd]
    all_goals contradiction

private lemma cutoff_gap (n B b : ℕ) :
    (start n B).potential - (iterations n B b : ℝ)*decrease n <
      Real.log ((((2:ℝ)^b)⁻¹ ^ 2)^n) := by
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2*(n:ℝ)*(B+b:ℝ) by positivity)
  have hpos : 0 < 1 / (2 * ((n:ℝ)+1)) := by positivity
  unfold State.potential
  rw [start_matrix,det_smul,det_one,mul_one,Fintype.card_fin]
  have e : (iterations n B b:ℝ)*decrease n =
      2*(n:ℝ)*(B+b:ℝ) + 1/(2*((n:ℝ)+1)) := by
    unfold iterations decrease
    push_cast
    field_simp
    ring
  rw [e]
  simp only [Real.log_pow, Real.log_inv,Nat.cast_ofNat]
  linarith only [hpos, hm]

theorem maximize_spec (hn : 1 < n) {A P : Set (V n)} {B : ℕ}
    (b : ℕ)
    {oracle : Vec n → FixedQuery.Action n} (sep : ∀ q, responds A P q (oracle q))
    (c : Vec n) :
    feasible A (Grid.maximize B b oracle c) ∧
      ∀ z : V n, ball z ((2^b)⁻¹) ⊆ P → ball z ((2^b)⁻¹) ⊆ ball 0 (2^B) →
        ∃ x ∈ ball z ((2^b)⁻¹), ¬ improves c (Grid.maximize B b oracle c) x := by
  have hs := slide_spec hn sep c (iterations n B b) 0 (start n B) (Grid.initial n B)
  refine ⟨hs.1, fun z hz ho => ?_⟩
  by_contra! h
  exact (not_le.mpr (cutoff_gap n B b)) (hs.2 z _ (by positivity) hz
      (ho.trans (start_contains B)) h)

/-- The auxiliary first coordinate permits the same update for dimension one. -/
def pad (x : Vec n) : Vec (n+1) := vecCons 0 x

@[simp] lemma pad_dot (a : Vec n) (x : V (n+1)) :
    realVec (pad a) ⬝ᵥ x = realVec a ⬝ᵥ vecTail x := by
  have e : realVec (pad a) = vecCons (0 : ℝ) (realVec a) := by
    ext i
    cases i using Fin.cases <;> simp [pad,realVec]
  rw [e,cons_dotProduct,zero_mul,zero_add]

@[simp] lemma tail_real (x : Vec (n+1)) :
    vecTail (realVec x) = realVec (vecTail x) := rfl

def subquery (q : WeakOptimizationQuery n) (y : Vec (n+1)) : WeakSeparationQuery n :=
  ⟨vecTail y, q.epsilon / 4, div_pos q.epsilon_pos (by norm_num)⟩

def step (o : SepOracle n) (q : WeakOptimizationQuery n) (y : Vec (n+1)) :
    FixedQuery.Action (n+1) :=
  match o (subquery q y) with
  | none => .inside
  | some a => .cut (pad a) 0

def cylinder (K : Set (V n)) : Set (V (n+1)) := {x | vecTail x ∈ K}

lemma smaller {x y : V n} {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (hy : y ∈ ball x r) : y ∈ ball x s :=
  le_trans hy (pow_le_pow_left₀ hr hrs 2)

/-- Move along a saturated coordinate before applying the weak cut. -/
lemma central {K : Set (V n)} {q : WeakSeparationQuery n} {a : Vec n}
    (ha : validSep K q (some a)) {x : V n} (hx : x ∈ core K q.delta) :
    realVec a ⬝ᵥ x ≤ realVec a ⬝ᵥ realVec q.point := by
  obtain ⟨_,⟨i,hi⟩,sep⟩ := ha
  have hs : realVec a i * realVec a i = 1 := by
    have hh : |realVec a i| = 1 := by unfold realVec; exact_mod_cast hi
    rw [← sq,← sq_abs,hh,one_pow]
  let v : V n := Pi.single i ((q.delta:ℝ) * realVec a i)
  have hv : v ⬝ᵥ v = (q.delta:ℝ)^2 := by
    simp [v,dotProduct,Pi.single_apply]
    nlinarith [congrArg (fun z => (q.delta:ℝ)^2 * z) hs]
  have hd : realVec a ⬝ᵥ v = q.delta := by
    simp [v,dotProduct,Pi.single_apply]
    nlinarith [congrArg (fun z => (q.delta:ℝ) * z) hs]
  have hm : x + v ∈ ball x q.delta := by
    change ((x+v)-x) ⬝ᵥ ((x+v)-x) ≤ _
    rw [add_sub_cancel_left,hv]
  have h := sep _ (hx hm)
  rw [dotProduct_add,hd] at h
  exact le_of_add_le_add_right h

lemma step_spec {K : Set (V n)} {o : SepOracle n} (ho : ∀ q, validSep K q (o q))
    (q : WeakOptimizationQuery n) (y : Vec (n+1)) :
    responds (cylinder (near K q.epsilon)) (cylinder (core K ((q.epsilon:ℝ)/4))) y
      (step o q y) := by
  have h := ho (subquery q y)
  unfold step
  cases e : o (subquery q y) <;> rw [e] at h
  case none =>
    obtain ⟨x,hx,hd⟩ := h
    have he : 0 < (q.epsilon:ℝ) := by exact_mod_cast q.epsilon_pos
    simp only [subquery,Rat.cast_div,Rat.cast_ofNat] at hd
    exact ⟨x,hx,smaller (by positivity) (by linarith) hd⟩
  case some a =>
    refine ⟨?_,fun x hx => ?_⟩
    · obtain ⟨i,hi⟩ := h.2.1
      intro hz
      have he := congrFun hz i.succ
      simp [pad] at he
      simp [he] at hi
    · rw [pad_dot,pad_dot,tail_real]
      apply central h
      simpa only [subquery,Rat.cast_div,Rat.cast_ofNat] using
        (show vecTail x ∈ core K ((q.epsilon:ℝ)/4) from hx)


/-- Retain exactly the centers at which a problem oracle is called.
The flag is false on cuts computed locally in the dual unit-ball test. -/
structure Run (n : ℕ) where
  answer : Option (Vec n)
  queries : List (Vec n)

def recordQuery (used : Bool) (x : Vec n) (l : List (Vec n)) :=
  if used then x :: l else l

def traceRun (f : Vec n → FixedQuery.Action n × Bool) (c : Vec n) :
    ℕ → ℕ → State n → Run n
  | 0, _, _ => ⟨none,[]⟩
  | k+1, t, E =>
    let s := f E.c
    let recd := recordQuery s.2 E.c
    match s.1 with
    | .inside =>
      if c = 0 then ⟨some E.c,recd []⟩ else
      let r := traceRun f c k (t+1) (Grid.next t E (-c))
      ⟨best c E.c r.answer,recd r.queries⟩
    | .cut a _ =>
      if a = 0 then ⟨none,recd []⟩ else
      let r := traceRun f c k (t+1) (Grid.next t E a)
      ⟨r.answer,recd r.queries⟩
    | _ => ⟨none,recd []⟩

def fits (W : ℕ) (x : Vec n) := ∀ i, EncodingSize.rational (x i) ≤ W

structure Bounded (k W : ℕ) (r : Run n) : Prop where
  count : r.queries.length ≤ k
  centers : ∀ x ∈ r.queries, fits W x
  answer : ∀ x ∈ r.answer, fits W x

private lemma record_bounds {k W : ℕ} {x : Vec n} {l : List (Vec n)}
    (hx : fits W x) (hk : l.length ≤ k) (hl : ∀ y ∈ l, fits W y) (b : Bool) :
    (recordQuery b x l).length ≤ k+1 ∧ ∀ y ∈ recordQuery b x l, fits W y := by
  cases b <;> simp [recordQuery,hx,hk,hk.trans (Nat.le_succ _)] <;> exact hl

theorem trace_spec (hn : 1 < n) (f : Vec n → FixedQuery.Action n × Bool)
    (c : Vec n) (k t : ℕ) (E : State n) {B N : ℕ} (g : Grid.Good B t E) (ht : t+k ≤ N) :
    (traceRun f c k t E).answer = Grid.slide (fun x => (f x).1) c k t E ∧
      Bounded k (Grid.width n B N) (traceRun f c k t E) := by
  induction k generalizing t E with
  | zero => exact ⟨rfl,le_rfl,by simp [traceRun],by simp [traceRun]⟩
  | succ k ih =>
    have hx : fits (Grid.width n B N) E.c := fun i =>
      (g.encoding.1 i).trans (Grid.width_mono (by omega) _ _)
    have hnil := record_bounds (k := k) (l := []) hx (by simp) (by simp) (f E.c).2
    rw [traceRun,Grid.slide]
    dsimp only
    cases (f E.c).1
    case inside =>
      by_cases hc : c = 0
      · simp only [if_pos hc]
        exact ⟨trivial,hnil.1,hnil.2,by simpa using hx⟩
      · simp only [if_neg hc]
        obtain ⟨he,hb⟩ := ih _ _ (g.step hn (neg_ne_zero.mpr hc)) (by omega)
        obtain ⟨hk,hl⟩ := record_bounds hx hb.count hb.centers (f E.c).2
        refine ⟨congrArg (best c E.c) he,hk,hl,?_⟩
        have ha := hb.answer
        generalize (traceRun f c k (t+1) (Grid.next t E (-c))).answer = a at ha ⊢
        cases a with
        | none => simpa [best] using hx
        | some y =>
          have hy := ha y rfl
          simp only [best]
          split <;> simp [hx,hy]
    case cut a b =>
      by_cases ha : a = 0
      · simp only [if_pos ha]
        exact ⟨trivial,hnil.1,hnil.2,by simp⟩
      · simp only [if_neg ha]
        obtain ⟨he,hb⟩ := ih _ _ (g.step hn ha) (by omega)
        obtain ⟨hk,hl⟩ := record_bounds hx hb.count hb.centers (f E.c).2
        exact ⟨he,hk,hl,hb.answer⟩
    all_goals exact ⟨rfl,hnil.1,hnil.2,by simp⟩

end Weak727
