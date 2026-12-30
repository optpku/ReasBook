/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReadSystem

/-! Assemble the already reduced fields of a rational. A caller possessing
the reduction invariants can use pack without repeating their checks. -/
namespace FlatnessBits.ReducedPair

def pack (neg : Bool) (p q : ℕ) (hq : q ≠ 0) (hp : p.Coprime q) : ℚ :=
  ⟨if neg then -(p : ℤ) else (p : ℤ), q, hq, by split <;> simpa using hp⟩

def make (neg : Bool) (p q : ℕ) : ℚ :=
  if hq : q ≠ 0 then
    if hp : p.Coprime q then pack neg p q hq hp else 0
  else 0

theorem make_eq (neg : Bool) (p q : ℕ) (hq : q ≠ 0) (hp : p.Coprime q) :
    make neg p q = pack neg p q hq hp := by
  rw [make, dif_pos hq, dif_pos hp]

theorem coprime (a d : ℕ) (hd : d ≠ 0) :
    (a / Nat.gcd a d).Coprime (d / Nat.gcd a d) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hd))

theorem denominator_pos (a d : ℕ) (hd : d ≠ 0) : 0 < d / Nat.gcd a d :=
  Nat.div_gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hd)

theorem fields (a : ℤ) (d : ℕ) (hd : d ≠ 0) :
    let p := a.natAbs / Nat.gcd a.natAbs d
    let q := d / Nat.gcd a.natAbs d
    let r := make (decide (a < 0)) p q
    r.num = (if a < 0 then -(p : ℤ) else (p : ℤ)) ∧ r.den = q ∧ 0 < r.den := by
  have hq := denominator_pos a.natAbs d hd
  dsimp only
  rw [make_eq _ _ _ hq.ne' (coprime a.natAbs d hd)]
  simp only [pack,decide_eq_true_eq,true_and]
  exact hq

theorem signed_div (a : ℤ) (g : ℕ) (hg : g ∣ a.natAbs) :
    (if a < 0 then -((a.natAbs / g : ℕ) : ℤ) else ((a.natAbs / g : ℕ) : ℤ)) =
      a / (g : ℤ) := by
  rw [Int.natCast_ediv]
  split
  next ha =>
    rw [← Int.neg_ediv_of_dvd (Int.natCast_dvd_natCast.mpr hg),
      Int.ofNat_natAbs_of_nonpos ha.le, neg_neg]
  next ha => rw [Int.natAbs_of_nonneg (not_lt.mp ha)]

theorem correct (a : ℤ) (d : ℕ) (hd : d ≠ 0) :
    make (decide (a < 0)) (a.natAbs / Nat.gcd a.natAbs d) (d / Nat.gcd a.natAbs d) =
      Rat.divInt a (d : ℤ) := by
  obtain ⟨hn,hq,_⟩ := fields a d hd
  rw [Rat.divInt_ofNat]
  apply Rat.ext
  · rw [hn, Rat.num_mkRat, if_neg hd, Nat.gcd_comm d]
    exact signed_div a _ (Nat.gcd_dvd_left _ _)
  · rw [hq, Rat.den_mkRat, if_neg hd, Nat.gcd_comm d]

theorem pack_correct (a : ℤ) (d : ℕ) (hd : d ≠ 0) :
    pack (decide (a < 0)) (a.natAbs / Nat.gcd a.natAbs d) (d / Nat.gcd a.natAbs d)
        (denominator_pos a.natAbs d hd).ne' (coprime a.natAbs d hd) =
      Rat.divInt a (d : ℤ) := by
  rw [← make_eq, correct a d hd]

end FlatnessBits.ReducedPair
