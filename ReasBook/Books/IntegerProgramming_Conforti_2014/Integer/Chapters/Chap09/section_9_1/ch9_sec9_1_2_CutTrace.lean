/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CutStep

namespace FlatnessBits.CutTrace
open Binary BitRoutine CutStep Polynomial
attribute [local irreducible] body

def radius (l k : ℕ) := l + k * (l + 1)
def width (l : ℕ) := 24 * radius l (2 * l) + 30
def bound (l : ℕ) := (2 * l+1) * body.fuel (width l)

theorem poly : ∃ p : Polynomial ℕ, ∀ l, p.eval l = bound l := by
  obtain ⟨q,hq⟩ := body.polynomial
  exact ⟨(2*X+1)*q.comp (24*(X+2*X*(X+1))+30),fun l => by
    simp only [bound,width,radius,eval_mul,eval_add,eval_comp,eval_X,eval_one,eval_ofNat,hq]⟩

def machine := Iterate.routine body.code bound poly

theorem length (a b : ℕ) (x y z v : ℤ) :
    (state a b x y z v).length = 4*(a.size+b.size+x.natAbs.size+y.natAbs.size+
      z.natAbs.size+v.natAbs.size)+30 := by
  simp [state,ScaledInequality.fields,row,List.ofFn_succ,SystemFrames.frame_length,
    integer,natural_length,Int.natAbs_natCast]
  omega

variable {a b l k : ℕ} {x y z v : ℤ}

theorem growth (hb : b.size ≤ l) (hx : x.natAbs.size ≤ radius l k)
    (hz : z.natAbs.size ≤ radius l k) (a : ℕ) :
    (z - (↑(b/a) : ℤ)*x).natAbs.size ≤ radius l (k+1) := by
  let t := l + radius l k
  have he : radius l (k+1) = t + 1 := by unfold t radius; rw [Nat.succ_mul]; omega
  have hq := (Nat.size_le_size (Nat.div_le_self b a)).trans hb
  have hm : (-(↑(b/a) : ℤ)*x).natAbs.size ≤ t := by
    rw [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
    exact (PairLcm.product_size _ _).trans (Nat.add_le_add hq hx)
  have hz' := Nat.size_le.mp (hz.trans (Nat.le_add_left _ l))
  have hm' := Nat.size_le.mp hm
  rw [he,Nat.size_le,pow_succ,sub_eq_add_neg,← neg_mul]
  exact (Int.natAbs_add_le _ _).trans_lt (by unfold t at *; omega)

def result (p : ℕ × ℤ × ℤ) := answer p.2.1 p.2.2

theorem trace (ha : a.size ≤ l) (hb : b.size ≤ l)
    (hx : x.natAbs.size ≤ radius l k) (hy : y.natAbs.size ≤ radius l k)
    (hz : z.natAbs.size ≤ radius l k) (hv : v.natAbs.size ≤ radius l k)
    (hk : k + GcdRounds.rounds b a ≤ 2 * l) :
    ∃ t, Iterate.Trace body.code (state a b x y z v)
      (result (Nat.xgcdAux a x y b z v)) t ∧
      t ≤ (GcdRounds.rounds b a + 1) * body.fuel (width l) := by
  induction a using Nat.strong_induction_on generalizing b x y z v k with
  | h a ih =>
    have hw : (state a b x y z v).length ≤ width l := by
      have hm : radius l k ≤ radius l (2 * l) :=
        Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ (by omega))
      have hl : l ≤ radius l k := Nat.le_add_right _ _
      rw [length,width]
      omega
    by_cases h : a = 0
    · subst a
      rw [Nat.xgcd_zero_left,GcdRounds.stop,zero_add,one_mul]
      obtain ⟨t,ht,hb'⟩ := RowLoop.price (stop b x y z v) hw
      exact ⟨_,.last ht,hb'⟩
    · rw [GcdRounds.step _ _ h] at hk
      have hr := Nat.mod_lt b (Nat.pos_of_ne_zero h)
      have hm : radius l k ≤ radius l (k+1) :=
        Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ (Nat.le_succ _))
      obtain ⟨u,hu,hu'⟩ := ih (b%a) hr ((Nat.size_le_size hr.le).trans ha) ha
        (growth hb hx hz a) (growth hb hy hv a) (hx.trans hm) (hy.trans hm) (by omega)
      obtain ⟨t,ht,ht'⟩ := RowLoop.price (step a b x y z v h) hw
      rw [Nat.xgcdAux_rec (Nat.pos_of_ne_zero h),← Int.natCast_ediv,GcdRounds.step _ _ h]
      refine ⟨_,.next ht hu,?_⟩
      rw [add_assoc,add_mul,one_mul]
      exact Nat.add_le_add ht' hu'

end FlatnessBits.CutTrace
