/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisIdentity

/-! Scale by n + 1 or its reciprocal. Both cases use the existing
integer product and fraction normalization programs. -/
namespace FlatnessBits.AxisScale
open Binary BitRoutine RowArithmetic GraphJoin FieldOps
open FieldOffset (cell query)
attribute [local irreducible] FieldOffset.cell CutFraction.normalize RowArithmetic.mul
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def readFactor := GraphJoin.take.seq (GraphHeader.inc.tail.seq DimensionRead.sizeField)

theorem factor_ok : readFactor.Emits (system A b) (integer (↑(n + 1 : ℕ))) := by
  have he := FieldOffset.carry m (GraphHeader.inc_spec n [])
  rw [List.append_nil,List.append_nil] at he
  rw [system,List.append_assoc (natural m ++ natural n)]
  exact chain (GraphJoin.take_spec _ _ _) (chain he (DimensionRead.secondNat m (n + 1)))

def factor := drop.seq (drop.seq readFactor)
theorem factor_at (i j : ℕ) :
    factor.Emits (query j i (system A b)) (integer (↑(n + 1 : ℕ))) := by
  rw [query,FramePair.natural_frame,FramePair.natural_frame]
  exact chain (dropped _ _) (chain (dropped _ _) (factor_ok A b))

def scalar (back : Bool) (d : ℕ) : ℚ :=
  if back then ((d : ℚ) + 1)⁻¹ else (d : ℚ) + 1

def scale (back : Bool) (p q : BitRoutine) :=
  if back then CutFraction.normalize (q.seq num) (mul p (q.seq den))
  else CutFraction.normalize (mul p (q.seq num)) (q.seq den)

theorem scaled {x : Bits} {p q : BitRoutine} {d : ℕ} {a : ℚ}
    (hp : p.Emits x (integer (↑(d + 1 : ℕ)))) (hq : q.Emits x (rational a)) (back : Bool) :
    (scale back p q).Emits x (rational (scalar back d * a)) := by
  have h₁ := chain hq (numerator _)
  have h₂ := chain hq (denominator _)
  have hd := a.den_pos
  have ha : 0 < ((d + 1 : ℕ) : ℤ) := by positivity
  cases back with
  | false =>
    have hh := LineFraction.normalized (multiplied hp h₁) h₂ (by positivity)
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Nat.cast_add,Nat.cast_one,
      mul_div_assoc,Rat.num_div_den] at hh
    exact hh
  | true =>
    have hh := LineFraction.normalized h₁ (multiplied hp h₂) (by positivity)
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Nat.cast_add,Nat.cast_one,
      div_mul_eq_div_div_swap,Rat.num_div_den,div_eq_inv_mul] at hh
    exact hh

def entry (back : Bool) := scale back factor cell

theorem entry_ok (back : Bool) (i : Fin m) (j : Fin n) :
    (entry back).Emits (query j.val i.val (system A b))
      (rational ((scalar back n • A) i j)) := by
  rw [Matrix.smul_apply,smul_eq_mul]
  exact scaled (factor_at A b i.val j.val) (SystemOffsets.matrix A b i j) back

end FlatnessBits.AxisScale
