/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexRows

namespace FlatnessBits.VertexConstraint
open Binary BitRoutine FieldOps GraphJoin RowArithmetic
open RowFamily (record)
open DescentPacket (wrap framed)
open scoped Matrix
attribute [local irreducible] GaugeProduct.product GaugeProduct.difference GaugeProduct.sum
variable {m n : ℕ} {p : BitRoutine} {s : Bits}

def sign := num.seq ChildRestore.flag

theorem negative (q : ℚ) : sign.Emits (rational q) [decide (q < 0)] := by
  have e : q.num < 0 ↔ q < 0 := by
    have hd : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
    conv => rhs; rw [← Rat.num_div_den q, div_lt_iff₀ hd,zero_mul]
    norm_cast
  simpa only [sign,e] using chain (numerator q) (RowFilter.sign_bit _)

def fetch (p : BitRoutine) := together (drop.seq (wrap false)) (peek.seq p)
def dot (p : BitRoutine) (f : Fin n → BitRoutine) :=
  GaugeProduct.sum (fun k => GaugeProduct.product
    ((fetch p).seq (RowAccess.cell k)) (peek.seq (f k)))
def violated (p : BitRoutine) (f : Fin n → BitRoutine) :=
  (GaugeProduct.difference ((fetch p).seq (IntegerRows.rhs n)) (dot p f)).seq sign

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (f : Fin n → BitRoutine) (v : Fin n → ℚ)

theorem fetched (hp : p.Emits s (system A b)) (i : Fin m) :
    (fetch p).Emits (record s i) (RowAccess.indexed i.val (system A b)) :=
  concat (chain (dropped _ _) (framed _)) (chain (peeked _ _) hp)

theorem multiplied (hp : p.Emits s (system A b))
    (hv : ∀ k, (f k).Emits s (rational (v k))) (i : Fin m) :
    (dot p f).Emits (record s i) (rational ((A *ᵥ v) i)) :=
  GaugeProduct.summed _ (fun k => A i k * v k)
    (fun k => GaugeProduct.times (chain (fetched A b hp i) (RowAccess.cell_spec A b i k))
      (chain (peeked _ _) (hv k)))

theorem violation (hp : p.Emits s (system A b))
    (hv : ∀ k, (f k).Emits s (rational (v k))) (i : Fin m) :
    (violated p f).Emits (record s i) [decide (b i < (A *ᵥ v) i)] := by
  have h := GaugeProduct.minus (chain (fetched A b hp i) (IntegerRows.right A b i))
    (multiplied A b f v hp hv i)
  simpa only [violated,sub_neg] using chain h (negative _)

end FlatnessBits.VertexConstraint
