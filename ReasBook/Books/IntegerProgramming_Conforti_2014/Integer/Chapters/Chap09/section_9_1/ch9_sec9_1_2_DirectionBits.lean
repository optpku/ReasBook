/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_GraphBits

/-! Integer directional objectives are data, including for the zero
direction. Translate them to denominator-one fields before generating
the two graph rows. No host conversion from integers to rationals. -/
namespace FlatnessBits.DirectionBits
open Stream Binary Polynomial GraphJoin
open BitRoutine (chain first second)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ)

def one := copyBit ⊙ₛ copyNat ⊙ₛ write (natural 1)

theorem convert_one (z : ℤ) : Reads one (integer z) (rational (z : ℚ)) := by
  have h := (copy_bit (decide (z < 0))).seq ((copy_nat z.natAbs).seq (writes (natural 1)))
  simpa only [rational,integer,Rat.num_intCast,Rat.den_intCast,List.append_nil,
    List.singleton_append,List.cons_append] using h

def castCode (n : ℕ) : BitRoutine :=
  ⟨program (repeatB one n),fun x ↦ 1+x+x+3*n,
    ⟨1+X+X+C (3*n),fun x ↦ by simp⟩⟩

theorem converted : (castCode n).Emits (vector d) (rationals (fun j ↦ (d j : ℚ))) := by
  have h := mapReads (a:=integer) (b:=fun z : ℤ ↦ rational (z : ℚ)) convert_one (List.ofFn d)
  have e : List.ofFn (fun j ↦ (d j : ℚ)) = (List.ofFn d).map (fun z : ℤ ↦ (z : ℚ)) := by
    rw [List.map_ofFn]; rfl
  rw [List.length_ofFn] at h
  have he := h.exact_run []
  rw [List.append_nil] at he
  rw [rationals,e,List.flatMap_map]
  refine ⟨_,run_mono he ?_⟩
  change 1+_+_ ≤ 1+(vector d).length+(vector d).length+3*n
  have hl : ((List.ofFn d).flatMap (fun z : ℤ ↦ rational (z : ℚ))).length =
      (vector d).length+3*n := by
    simp only [vector,flat_length,rational,Rat.num_intCast,Rat.den_intCast,
      List.length_append,show (natural 1).length = 3 by rfl,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm n 3]
  rw [hl]
  unfold vector
  omega

def input := frame (vector d) ++ system A b
def encoded := system (Graph.mat A d) (Graph.rhs b)

def pairRows (n : ℕ) :=
  erase.tail.seq (BitRoutine.head false ((castCode n).seq (GraphRows.routine n)))

def routine (n : ℕ) : BitRoutine :=
  together (together (introCode n) (pairRows n)) (unindex.seq (GraphTail.routine n))

theorem emits : (routine n).Emits (input A b d) (encoded A b d) := by
  have hd : unindex.Emits (input A b d) (system A b) :=
    first false _ (show erase.Emits (vector d) [] from ⟨1,rfl⟩)
  have hh := GraphHeader.emits n m []
  rw [List.append_nil,List.append_nil] at hh
  have hi : (introCode n).Emits (input A b d) (natural (m+2) ++ natural (n+1)) := by
    refine chain hd (chain ?_ hh)
    rw [system,List.append_assoc (natural m ++ natural n)]
    exact take_spec _ _ _
  have he : erase.Emits (system A b) [] := ⟨1,rfl⟩
  have h := concat (concat hi (chain (second (vector d) he)
      (first false [] (chain (converted d) (GraphRows.emits _)))))
    (chain hd (GraphTail.emits A b))
  have hr : rationals (Graph.rhs b) = rational 0 ++ rational 0 ++ rationals b := by
    simp only [Graph.rhs,rationals,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,
      List.flatMap_cons,List.append_assoc]
  unfold encoded system
  rw [hr,List.ofFn_succ,List.ofFn_succ (n:=m),List.flatMap_cons,List.flatMap_cons]
  simpa only [Graph.mat,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,FrameMachine.output,
    Bool.false_eq_true,if_false,List.append_nil,List.append_assoc,routine,pairRows,input] using h

theorem length : (vector d).length = 2*EncodingSize.integerVector d := by
  have h (z : ℤ) : (integer z).length = 2*EncodingSize.integer z := by
    rw [integer,List.length_cons,natural_length,EncodingSize.integer_eq]; omega
  simp only [vector,flat_length,h,EncodingSize.integerVector,Finset.mul_sum]

theorem textbook (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ) (c : Fin n → ℤ), ∃ t,
    IndexedCode.compute (routine n) (input U v c) = some (encoded U v c,t) ∧
      (encoded U v c).length < t ∧ t ≤ p.eval (ProjectionPolynomial.size U v c) := by
  obtain ⟨p,hp⟩ := (routine n).polynomial
  refine ⟨p.comp (5*X+C (2*n.size+3)),?_⟩
  intro m U v c
  obtain ⟨t,ht,hl,hb⟩ := IndexedCode.measured (emits U v c)
  refine ⟨t,ht,hl,hb.trans ?_⟩
  rw [← hp,eval_comp,eval_add,eval_mul,eval_ofNat,eval_X,eval_C]
  apply evalMono
  rw [input,List.length_append,SignedSum.frame_size,length,ProjectionPolynomial.size]
  have := (size_bounds U v).2
  omega

end FlatnessBits.DirectionBits
