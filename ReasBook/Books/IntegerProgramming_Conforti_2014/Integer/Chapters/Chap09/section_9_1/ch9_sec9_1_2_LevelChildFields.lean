/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelVisit

namespace FlatnessBits.LevelChildFields
open BranchSearch Binary Polynomial
variable {m n : ℕ}

open QueueFields SignedVectorWriter
open EncodingSize (integerVector)

def write (z : Fin (n+1) → ℤ) (xs : Bits) : Output :=
  let (v,t) := QueueBuild.collect put (List.ofFn z)
  let (a,u) := framed v
  let (b,w) := framed xs
  cat (a,t+u) (b,w)

noncomputable def overhead := QueueBuild.limit SignedOutput.bound

theorem written (z : Fin (n+1) → ℤ) (xs : Bits) :
    ∃ t, write z xs = (frame (vector z) ++ frame xs,t) ∧
      t + (frame (vector z) ++ frame xs).length ≤
      overhead.eval (vector z).length + 9*((vector z).length+xs.length)+15 := by
  obtain ⟨t,ht,bt⟩ := QueueBuild.writes put integer signed
    (fun _ => List.cons_ne_nil _ _) (List.ofFn z)
  change QueueBuild.collect put _ = (vector z,t) at ht
  change t ≤ overhead.eval (vector z).length at bt
  simp only [write,ht,framed_spec,cat_spec,List.length_append,SystemFrames.frame_length]
  exact ⟨_,rfl,by omega⟩

def body (c : Cut n) (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (j : ℤ) := do
  let ((z,xs),t) ← LayerOutput.run c A b j
  let (ys,u) := write z xs
  return (ys,t+u)

def entry (p : PortBatch.Pair) := frame p.1 ++ frame p.2

theorem pack (ps : List PortBatch.Pair) : ps.flatMap entry = PortBatch.pack ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.flatMap_cons,entry,List.append_assoc,ih,PortBatch.pack]

theorem bounded (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ} (c : Cut n)
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (j : ℤ) (s : ℕ),
    coefficientGcd c.d ∣ j → rational_linear_system_encoding_size A b ≤ s →
    integerVector c.d ≤ s → EncodingSize.integer j ≤ s →
    (∀ i k, EncodingSize.integer (c.T i k) ≤ s) →
    ∃ t, body c A b j = some (entry (DescentShared.pair c A b j),t) ∧
      t + (entry (DescentShared.pair c A b j)).length ≤ p.eval s := by
  obtain ⟨p,hp⟩ := LayerOutput.bounded n
  refine ⟨overhead.comp (2*p)+19*p+15,?_⟩
  intro m c A b j s hd hs hv hj ht
  obtain ⟨t,h,bt⟩ := hp c A b j s hd hs hv hj ht
  obtain ⟨u,hu,bu⟩ := written (c.origin j) (system (c.childA A) (c.childb A b j))
  refine ⟨t+u,?_,?_⟩
  · simp only [body,h,hu,Option.bind_eq_bind,Option.bind_some,Option.pure_def,entry,DescentShared.pair]
  · have he : (vector (c.origin j)).length ≤ 2*p.eval s := by
      rw [RestoreSize.vector_bits]; omega
    have hm := evalMono overhead he
    have eq := RestoreSize.vector_bits (c.origin j)
    simp only [entry,DescentShared.pair,eval_add,eval_comp,eval_mul,eval_ofNat]
    omega

end FlatnessBits.LevelChildFields
