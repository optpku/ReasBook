/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ThinFamily

/-! Recover the right hand side of an affine equation from a narrow
integer direction. The denominator bound is independent of the size of
the integral normal. This module does not choose the direction. -/
namespace EllipsoidCut.Grid.Reduce
open EncodingSize FixedQuery
open scoped Matrix
variable {n m k : ℕ}

lemma denominator {H : ℕ} {x a : Vec n} (ha : clears 1 a)
    (hx : rationalVector x ≤ H) : (a ⬝ᵥ x).den ≤ 2^H := by
  obtain ⟨z,hz⟩ := integral_score (D:=1) ha x
  rw [Nat.cast_one,one_mul] at hz
  have hp : 0 < (denom x:ℤ) := by exact_mod_cast denom_pos x
  have hpq : 0 < (denom x:ℚ) := by exact_mod_cast denom_pos x
  have hq : a ⬝ᵥ x = Rat.divInt z (denom x) := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,eq_div_iff (by positivity),mul_comm,hz]
  rw [hq,Rat.den_divInt,if_neg hp.ne',Int.natAbs_natCast]
  exact (Nat.div_le_self _ _).trans ((denom_le x).trans (Nat.pow_le_pow_right (by decide) hx))

def slack (H : ℕ) := (Cell.natural 1).div (Cell.natural (2^(2*H+2)))
def radiusSq (H : ℕ) := (slack H).mul (slack H)

lemma slack_eq (H : ℕ) : (slack H).val = margin H/2 := by
  simp only [slack,Cell.div_val,Cell.natural,Cell.read,Nat.cast_one,Nat.cast_pow,
    Nat.cast_ofNat,margin]
  rw [pow_add,mul_comm 2 H,pow_mul]
  ring

def left (E : State n) (H : ℕ) (a : Vec n) :=
  (Cell.dot (Cell.read ∘ a) (Cell.read ∘ E.c)).sub (slack H)

lemma left_eq (E : State n) (H : ℕ) (a : Vec n) :
    (left E H a).val = a ⬝ᵥ E.c-margin H/2 := by
  rw [left,Cell.sub_val,slack_eq,Cell.dot_val]
  rfl

def readLevel (E : State n) (H : ℕ) (a : Vec n) :=
  let z := left E H a
  let w := post H ![(1:ℚ)] ![z.val]
  (w.1,put z+w.2)

lemma read_eq (E : State n) (H : ℕ) (a : Vec n) :
    (readLevel E H a).1 = recover H (a ⬝ᵥ E.c-margin H/2)
      ((a ⬝ᵥ E.c-margin H/2)+margin H) := by
  have h := (post_spec H (c:=![(1:ℚ)]) (y:=![(left E H a).val]) le_rfl le_rfl).1
  simpa [readLevel,dotProduct,left_eq] using h

def Narrow (E : State n) (H : ℕ) (a : Vec n) :=
  (quad E a).val ≤ (radiusSq H).val

lemma read_at {E : State n} {H : ℕ} {a x : Vec n} (ha : clears 1 a)
    (hn : Narrow E H a) (hx : rationalVector x ≤ H) (hc : realVec x ∈ E.carrier) :
    (readLevel E H a).1 = some (a ⬝ᵥ x) := by
  have hw := hc (realVec a)
  rw [dotProduct_sub,← cast_dot,← cast_dot,← cast_quad] at hw
  rw [Narrow,quad_eq,radiusSq,Cell.mul_val,slack_eq,← sq] at hn
  have h : (a ⬝ᵥ x-a ⬝ᵥ E.c)^2 ≤ (margin H/2)^2 := by
    exact_mod_cast hw.trans (Rat.cast_le.mpr hn)
  have hp : 0 < margin H := by unfold margin; positivity
  have hs := abs_le.mp (le_of_sq_le_sq (by simpa only [sq_abs] using h :
    |a ⬝ᵥ x-a ⬝ᵥ E.c|^2 ≤ (margin H/2)^2) (by positivity))
  rw [read_eq]
  apply recover_spec (denominator ha hx) (by linarith) (by linarith)
  rw [add_sub_cancel_left,margin]
  field_simp
  norm_num

def Equation (P : Set (V n)) (a : Vec n) : Option ℚ → Prop
  | none => P = ∅
  | some b => ∀ x ∈ P, realVec a ⬝ᵥ x = (b:ℝ)

theorem read_ok {P : Set (V n)} {E : State n} {H : ℕ} {a : Vec n}
    (hp : Hull P H) (hc : P ⊆ E.carrier) (ha : clears 1 a) (hn : Narrow E H a) :
    Equation P a (readLevel E H a).1 := by
  obtain ⟨k,v,eq,hw⟩ := hp
  have h (i) : (readLevel E H a).1 = some (a ⬝ᵥ v i) := by
    apply read_at ha hn (hw i)
    apply hc
    rw [eq]
    exact subset_convexHull ℝ _ ⟨i,rfl⟩
  cases e : (readLevel E H a).1 with
  | none =>
    have he : Set.range (fun i => realVec (v i)) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨i,rfl⟩
      have hi := h i
      rw [e] at hi
      contradiction
    change P = ∅
    rw [eq,he,convexHull_empty]
  | some b =>
    intro x hx
    rw [eq] at hx
    change x ∈ {z | realVec a ⬝ᵥ z = (b:ℝ)}
    refine convexHull_min ?_ ?_ hx
    · rintro _ ⟨i,rfl⟩
      have hi := (Option.some.inj (e.symm.trans (h i)))
      exact (cast_dot _ _).symm.trans (congrArg (fun q : ℚ => (q:ℝ)) hi.symm)
    · intro y hy z hz r s _ _ hrs
      simp only [Set.mem_setOf_eq,dotProduct_add,dotProduct_smul,smul_eq_mul] at hy hz ⊢
      rw [hy,hz,← add_mul,hrs,one_mul]

end EllipsoidCut.Grid.Reduce
