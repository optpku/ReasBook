/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.SupportSeparation

/-! Page 322. Retain the *actual* rational enclosing ellipsoid if the
center search fails. A thin body is not a proof of infeasibility. -/
open private EllipsoidCut.Grid.cutoff_gap from IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.GridSearch
namespace EllipsoidCut.Grid.Reduce
open EncodingSize FixedQuery
open scoped Matrix
variable {n m k : ℕ}

inductive Result (n : ℕ)
  | found (x : Vec n)
  | impossible
  | thin (E : State n)

def bytes (E : State n) := rationalVector E.c+∑ i, rationalVector (E.Q i)

def loop (p : Callback.Code n) (T : ℕ) : ℕ → ℕ → State n → Result n × ℕ
  | 0,_,E => (.thin E,1+bytes E)
  | k+1,t,E =>
    let r := p.run E.c
    let b := 4*(T+1)+rationalVector E.c+r.2
    match r.1 with
    | .inside => (.found E.c,b+rationalVector E.c)
    | .cut a _ =>
      if a = 0 then (.impossible,b+rationalVector a)
      else
        let u := step t E a
        let z := loop p T k (t+1) u.1
        (z.1,b+rationalVector a+u.2+z.2)
    | _ => (.impossible,b)

def Invariant (P : Set (V n)) (B T : ℕ) (L : ℝ) : Result n → Prop
  | .found x => realVec x ∈ P
  | .impossible => P = ∅
  | .thin E => P ⊆ E.carrier ∧ Good B T E ∧ E.potential ≤ L

lemma loop_spec (hn : 1 < n) (p : Callback.Code n) {P : Set (V n)}
    (ok : ∀ q, Separates P q (Callback.oracle p q)) {B T U : ℕ}
    (hu : ∀ q, rationalVector q ≤ querySize n B T → (p.run q).2 ≤ U)
    (k t : ℕ) (ht : t+k = T) (E : State n) (g : Good B t E) (hP : P ⊆ E.carrier) :
    Invariant P B T (E.potential-(k:ℝ)*decrease n) (loop p T k t E).1 ∧
    (loop p T k t E).2 ≤ 1+k*roundCost n B T 0 U+(n+1)*querySize n B T := by
  induction k generalizing t E with
  | zero =>
    have he : t = T := by omega
    subst t
    simp only [loop,Invariant,Nat.cast_zero,zero_mul,sub_zero,le_refl,zero_mul,add_zero]
    exact ⟨⟨hP,g,trivial⟩,Nat.add_le_add_left g.total_size _⟩
  | succ k ih =>
    have ht' : t ≤ T := by omega
    have hx : rationalVector E.c ≤ querySize n B T :=
      g.query_size.trans (Nat.mul_le_mul_left _ (width_mono ht' n B))
    have hb := hu E.c hx
    have budget : roundCost n B T 0 U =
        4*(T+1)+querySize n B T+U+2*0+querySize n B T+U+
        stepCost n B T (0+U)+compareCost 0 (querySize n B T) := rfl
    have h := ok E.c
    unfold Callback.oracle at h
    rw [loop,Nat.succ_mul k]
    cases e : (p.run E.c).1 <;> rw [e] at h
    case inside => exact ⟨h,by dsimp only; omega⟩
    case cut a b =>
      have ha := p.written E.c e
      dsimp only
      split <;> rename_i hz
      · refine ⟨Set.eq_empty_of_forall_notMem ?_,by dsimp only; omega⟩
        intro x hx
        have hf := (h.1 x hx).trans_lt h.2
        simp [hz,realVec,dotProduct] at hf
      · obtain ⟨_,_,_,hd,keep⟩ := next_spec hn t E g.pos g.floor hz
        have hp : P ⊆ (next t E a).carrier := fun x hx =>
          keep x (hP hx) ((h.1 _ hx).trans h.2.le)
        obtain ⟨hh,hc⟩ := ih _ (by omega) _ (g.step hn hz) hp
        have hs := step_le (A:=0+U) g ht' (a:=a) (by omega)
        rw [step_eq]
        refine ⟨?_,by dsimp only; omega⟩
        cases eq : (loop p T k (t+1) (next t E a)).1 <;> rw [eq] at hh
        case thin =>
          refine ⟨hh.1,hh.2.1,?_⟩
          rw [Nat.cast_succ]
          linarith only [hh.2.2,hd]
        all_goals exact hh
    all_goals contradiction

def Valid (P : Set (V n)) (B b : ℕ) : Result n → Prop
  | .found x => realVec x ∈ P
  | .impossible => P = ∅
  | .thin E => P ⊆ E.carrier ∧ Good B (iterations n B b) E ∧
      (realMat E.Q).det < ((((2:ℝ)^b)⁻¹ ^ 2)^n)

def search (B b : ℕ) (p : Callback.Code n) :=
  let T := iterations n B b
  let z := loop p T T 0 (start n B).store
  (z.1,initialCost n B+z.2)

theorem search_spec (hn : 1 < n) (p : Callback.Code n) {P : Set (V n)}
    (ok : ∀ q, Separates P q (Callback.oracle p q)) {B b U : ℕ}
    (hu : ∀ q, rationalVector q ≤ querySize n B (iterations n B b) → (p.run q).2 ≤ U)
    (hP : P ⊆ ball 0 (2^B)) :
    Valid P B b (search B b p).1 ∧
    (search B b p).2 ≤ runCost n B (iterations n B b) 0 U+(n+1)*querySize n B (iterations n B b) := by
  obtain ⟨h,hc⟩ := loop_spec hn p ok hu (iterations n B b) 0 (Nat.zero_add _) _ (initial n B)
    (hP.trans (start_contains _))
  simp only [search,State.store_eq]
  refine ⟨?_,by unfold runCost; omega⟩
  cases e : (loop p _ _ _ _).1 <;> rw [e] at h
  case thin E =>
    refine ⟨h.1,h.2.1,?_⟩
    have hh := h.2.2.trans_lt (EllipsoidCut.Grid.cutoff_gap n B b)
    exact lt_of_not_ge fun ge => hh.not_ge (Real.log_le_log (by positivity) ge)
  all_goals exact h

end EllipsoidCut.Grid.Reduce
