/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackAppend

namespace FlatnessBits.StackEmit
open FractionExpr StackAppend StackFrames

def fields (f : WordReduce.Fields) : Writer :=
  StackAppend.seq
    (StackAppend.seq (write (FlatnessBits.run EmitFields.signCode [f.negative] 3))
      (write (StackWords.emit f.top))) (write (StackWords.emit f.bottom))

theorem fields_exact {f : WordReduce.Fields} {ys : Bits} {t : ℕ}
    (h : EmitFields.run f = some (ys, t)) :
    Runs (fields f) ys (t + 2 * ys.length + 6) := by
  unfold EmitFields.run at h
  obtain ⟨⟨a, r⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨b, s⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨c, u⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have eq := sequence (sequence (written ha) (written hb)) (written hc)
  unfold fields
  rw [StackWords.emit_eq, StackWords.emit_eq]
  convert eq using 1
  simp only [List.length_append]
  omega

def scalar (e : Expr) : Writer := fun acc ↦ do
  let (x, y, t) ← StackEval.eval (weight e) e
  let (f, u) ← WordReduce.run x y
  let (zs, v) ← fields f acc
  return (zs, t + u + v)

def cost (e : Expr) :=
  StackEval.charge (weight e) e + WordReduce.cost (weight e) (num e) (den e).natAbs +
    (EmitFields.cost (weight e) (num e) (den e).natAbs + 2 * (rational (val e)).length + 6)

theorem execution (e : Expr) : Runs (scalar e) (rational (val e)) (cost e) := by
  obtain ⟨ha, hb⟩ := fits e
  have hd : (den e).natAbs.size + 1 ≤ weight e := by rw [EncodingSize.integer_eq] at hb; omega
  have hp : (den e).natAbs ≠ 0 := mt Int.natAbs_eq_zero.mp (den_pos e).ne'
  have he : ((den e).natAbs : ℤ) = den e := Int.natAbs_of_nonneg (den_pos e).le
  have hr := WordReduce.execution _ _ _ ha hd hp
  have ho := EmitFields.execution _ _ _ ha hd hp
  rw [he] at hr
  rw [he, value] at ho
  intro acc
  simp only [scalar, StackEval.execution e _ le_rfl, Option.bind_eq_bind,
    Option.bind_some, hr, fields_exact ho acc]
  rfl

theorem comparison (e : Expr) : Compared (EmitExpression.cost e) (cost e) := by
  have hw : 0 < weight e := by cases e <;> rw [weight] <;> omega
  have h := StackEval.comparison _ hw e
  have hr := VertexLength.reduced_size e
  unfold Compared cost EmitExpression.cost EmitFields.cost EmitNatural.cost
  rw [rational_length]
  omega

theorem same (e : Expr) : Refines (EmitExpression.run e) (scalar e) := by
  intro xs t h
  rw [EmitExpression.execution] at h
  cases h
  exact ⟨_, execution e, comparison e⟩

def header (n : ℕ) := write (StackWords.emit (Binary.word n.size n))
def headerCost (n : ℕ) := EmitNatural.cost n.size n + (2 * (natural n).length + 2)

theorem header_exact (n : ℕ) : Runs (header n) (natural n) (headerCost n) := by
  rw [header, StackWords.emit_eq]
  exact written (EmitNatural.execution _ _ le_rfl)

theorem header_bound (n : ℕ) : Compared (EmitNatural.cost n.size n) (headerCost n) := by
  unfold Compared headerCost EmitNatural.cost
  rw [natural_length]
  omega

end FlatnessBits.StackEmit
