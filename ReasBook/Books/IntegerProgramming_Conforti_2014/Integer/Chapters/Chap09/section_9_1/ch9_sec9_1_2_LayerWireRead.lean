/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerFeedstock

namespace FlatnessBits.LayerWireRead
open Binary BranchSearch Polynomial
open DescentControl (Eligible)
open ProjectionPolynomial (size)
variable {m n : ℕ}
open ReadDigits (trace)

def code : Program :=
  [.pop false 5 4 1, .pop false 5 2 3, .emit false 0, .emit true 0, .halt]

def tick (a : Option (Bits × Bits × ℕ)) := do
  let (x,y,t) ← a
  return (x,y,t+1)

theorem prefix_read (xs tail acc : Bits) (f : ℕ) :
    trace code (f + (3 * xs.length + 2)) ⟨0,frame xs ++ tail,[],acc⟩ =
      some (acc.reverse ++ xs,tail,3 * xs.length + 2) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.append_nil]
    rfl
  | cons b xs ih =>
    have e (g : ℕ) : trace code (g+3) ⟨0,true :: b :: (frame xs ++ tail),[],acc⟩ =
        tick (tick (tick (trace code g ⟨0,frame xs ++ tail,[],b::acc⟩))) := by
      cases b <;> rfl
    rw [List.length_cons,show 3 * (xs.length + 1) + 2 = 3 * xs.length + 2 + 3 by omega,
      ← Nat.add_assoc,frame,List.cons_append,List.cons_append,e,ih,List.reverse_cons,
      List.append_assoc,List.singleton_append]
    rfl

def splitInput (xs : Bits) := trace code (2 * xs.length + 2) ⟨0,xs,[],[]⟩

theorem split_ok (xs tail : Bits) :
    splitInput (frame xs ++ tail) = some (xs,tail,3 * xs.length + 2) := by
  have h := prefix_read xs tail [] (xs.length + 2 * tail.length + 2)
  rw [splitInput,show 2 * (frame xs ++ tail).length + 2 =
      xs.length + 2 * tail.length + 2 + (3 * xs.length + 2) by
    rw [List.length_append,SystemFrames.frame_length]; omega]
  exact h

def decode (n : ℕ) (xs : Bits) := do
  let (first,tail,t) ← splitInput xs
  let (d,[],u) ← ReadSystem.many CompactSigned.int (n+1) first | none
  let (s,v) ← CanonicalInput.decode tail
  return (d,s,t+u+v)

theorem measured (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (d : Fin (n+1) → ℤ),
    ∃ t, decode n (DirectionBits.input A b d) = some (d,⟨m,n+1,A,b⟩,t) ∧
      t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := CanonicalInput.encoded
  refine ⟨10*X + 2 + p.comp (5*X+C (2*(n+1).size+2)),?_⟩
  intro m A b d
  obtain ⟨t,ht,bt⟩ := CertificateReader.body d
  obtain ⟨v,hv,bv⟩ := hp ⟨m,n+1,A,b⟩
  change CanonicalInput.decode (system A b) = _ at hv
  refine ⟨3*(vector d).length+2+t+v,?_,?_⟩
  · simp only [decode, DirectionBits.input,split_ok, CompactSigned.int_eq, ht, hv,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · simp only [eval_add,eval_mul,eval_ofNat,eval_X,eval_comp,eval_C,size]
    rw [RestoreSize.vector_bits] at bt ⊢
    apply Nat.add_le_add (by omega)
    apply bv.trans
    apply evalMono
    exact (size_bounds A b).2.trans (by omega)

end FlatnessBits.LayerWireRead
