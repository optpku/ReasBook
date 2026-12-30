/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ReplaySeparation

/-! Truncation with an opaque separator. Only the added coordinate box
is scanned. No instruction of the input program is inspected. -/
namespace EllipsoidCut.Grid.Opaque
open EncodingSize FixedQuery Homogeneous Truncate
open scoped Matrix
variable {n m : ℕ}

lemma enlarge {P : Set (V n)} {H : ℕ} (h : Sufficient P H) : Sufficient P (H+1) := by
  intro a b hf hr
  exact h a b (fun z hz => hf z ⟨hz.1,fun i => (hz.2 i).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))⟩) hr

lemma full_region {P : Set (V n)} {H : ℕ} (h : Sufficient P H)
    (hc : Convex ℝ P) (hi : (interior P).Nonempty) :
    (interior (Truncate.region P (H+1))).Nonempty := by
  obtain ⟨x,hx⟩ := h.nonempty (hi.mono interior_subset)
  let D := ⋂ i, {y : V n | |y i| < 2^(H+1+1)}
  have ho : IsOpen D := isOpen_iInter_of_finite fun _ =>
    isOpen_lt (by fun_prop) continuous_const
  have hd : x ∈ D := Set.mem_iInter.mpr fun i => (hx.2 i).trans_lt
    (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _))
  have he : x ∈ closure (interior P) := by
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure hx.1
  obtain ⟨z,hz,hp⟩ := mem_closure_iff.mp he D ho hd
  refine ⟨z,interior_maximal ?_ (ho.inter isOpen_interior) ⟨hz,hp⟩⟩
  exact fun y hy => ⟨interior_subset hy.2,fun i => le_of_lt (Set.mem_iInter.mp hy.1 i)⟩

def shell (n H : ℕ) := rows (signs n) (fun _ => 2^H) (List.finRange (n+n))
def boxSet (n H : ℕ) := {x : V n | ∀ j, |x j| ≤ 2^(H+1)}

lemma shell_ok (H : ℕ) (q : Vec n) : Separates (boxSet n H) q ((shell n H).run q).1.1 := by
  rw [Plan.run_correct]
  apply rows_correct
  · intro i x hx
    rw [Rat.cast_pow,Rat.cast_ofNat]
    exact (Truncate.box x H).mp hx i
  · intro h
    apply (Truncate.box _ _).mpr
    intro i
    simpa using h i (by simp)

def shellCost (n H Q : ℕ) := (n+n)*rowOverhead (Q+n*25+(H+3))+1

lemma shell_le (H : ℕ) (q : Vec n) :
    ((shell n H).run q).2 ≤ shellCost n H (rationalVector q) := by
  let W := rowOverhead (rationalVector q+n*25+(H+3))
  have aux (l : List (Fin (n+n))) :
      ((rows (signs n) (fun _ => 2^H) l).run q).2 ≤ l.length*W+1 := by
    induction l with
    | nil => simp [rows,Plan.run,Action.write]
    | cons i is ih =>
      have h := addRow_cost (rows (signs n) (fun _ => 2^H) is) (signs n i) (2^H) q
      have hb := vec_le (sign_bits i)
      have p := power_width H
      have hw : rowOverhead (rationalVector q+rationalVector (signs n i)+rational (2^H)) ≤ W := by
        unfold W rowOverhead QueryBits.bound
        gcongr
      rw [List.length_cons,Nat.succ_mul]
      exact h.trans ((Nat.add_le_add hw ih).trans (by omega))
  simpa only [List.length_finRange] using aux (List.finRange (n+n))

def setupCost (n H : ℕ) := (n+n)*(n*(n+25)+H+8)+2

def call (H : ℕ) (f : Vec n → Action n × ℕ) (q : Vec n) :=
  let a := (shell n H).run q
  let w := setupCost n H+a.2
  if Axis.inside a.1.1 then
    let z := f q
    (z.1,w+z.2)
  else (a.1.1,w)

def wrap (H : ℕ) (p : Callback.Code n) : Callback.Code n where
  run := call H p.run
  written := by
    intro q a b e
    simp only [call] at e ⊢
    split at e <;> rename_i he
    · rw [if_pos he]
      exact (p.written q e).trans (Nat.le_add_left _ _)
    · rw [if_neg he]
      exact (cut_length _ _ e).trans (Nat.le_add_left _ _)

lemma wrap_ok (H : ℕ) (p : Callback.Code n) {P : Set (V n)}
    (h : ∀ q, Separates P q (Callback.oracle p q)) (q : Vec n) :
    Separates (Truncate.region P H) q (Callback.oracle (wrap H p) q) := by
  have hb := shell_ok H q
  simp only [Callback.oracle,wrap,call]
  cases e : ((shell n H).run q).1.1 <;> rw [e] at hb
  case inside =>
    have hp := h q
    simp only [Callback.oracle] at hp
    simp only [Axis.inside,if_true]
    cases he : (p.run q).1 <;> rw [he] at hp
    case inside => exact ⟨hp,hb⟩
    case cut a b => exact ⟨fun z hz => hp.1 z hz.1,hp.2⟩
    all_goals contradiction
  case cut a b => exact ⟨fun z hz => hb.1 z hz.2,hb.2⟩
  all_goals contradiction

lemma wrap_le (H : ℕ) (p : Callback.Code n) (q : Vec n) :
    ((wrap H p).run q).2 ≤ setupCost n H+shellCost n H (rationalVector q)+(p.run q).2 := by
  have h := shell_le H q
  simp only [wrap,call]
  split <;> dsimp only <;> omega

def direct (p : Plan n) : Callback.Code n where
  run q := ((p.run q).1.1,(p.run q).2)
  written q _ _ e := cut_length p q e

end EllipsoidCut.Grid.Opaque
