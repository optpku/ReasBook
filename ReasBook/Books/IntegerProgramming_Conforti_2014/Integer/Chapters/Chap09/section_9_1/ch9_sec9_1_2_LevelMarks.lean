/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelSelect

namespace FlatnessBits.LevelMarks

open Polynomial LevelSelect

def mark (g : ℕ) (j : ℤ) := decide ((g : ℤ) ∣ j)

/-- Form a single marked field from the division test and the signed writer. -/
def field (g : ℕ) (j : ℤ) : Option (Bits × ℕ) := do
  let (b,t) ← DividesWord.run g j
  let (xs,u) := SignedVectorWriter.put j
  let (ys,v) := RoutineRun.attach [b] xs
  return (ys,t+u+v)

def emit (g : ℕ) : List ℤ → Option (Bits × ℕ)
  | [] => some (RoutineRun.attach [] [])
  | j :: js => do
    let a ← field g j
    let b ← emit g js
    return QueueFields.cat a b

theorem bits (j : ℤ) : (integer j).length = 2 * EncodingSize.integer j := by
  rw [integer,List.length_cons,natural_length,EncodingSize.integer_eq]
  omega

noncomputable def volume : Polynomial ℕ := X * (2*X+1)

theorem length (f : ℤ → Bool) (js : List ℤ) (s : ℕ)
    (hj : ∀ j ∈ js, EncodingSize.integer j ≤ s) :
    (tagged f js).length ≤ js.length * (2*s+1) := by
  induction js with
  | nil => simp [tagged]
  | cons j js ih =>
    have h := hj j List.mem_cons_self
    specialize ih (fun k hk => hj k (List.mem_cons_of_mem j hk))
    unfold tagged at *
    rw [List.flatMap_cons,List.length_append,List.length_cons,bits,List.length_cons,
      Nat.succ_mul js.length]
    omega

theorem space (f : ℤ → Bool) (js : List ℤ) (s : ℕ) (hs : js.length ≤ s)
    (hj : ∀ j ∈ js, EncodingSize.integer j ≤ s) :
    (tagged f js).length ≤ volume.eval s := by
  simp only [volume,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]
  exact (length f js s hj).trans (Nat.mul_le_mul_right _ hs)

theorem produced : ∃ p : Polynomial ℕ, ∀ g : ℕ, ∀ j : ℤ, ∀ s : ℕ,
    g.size ≤ s → EncodingSize.integer j ≤ s →
    ∃ t, field g j = some (mark g j :: integer j,t) ∧ t ≤ p.eval s := by
  obtain ⟨q,hq⟩ := DividesWord.certified
  refine ⟨q.comp (X+1+X) + SignedOutput.bound.comp (2*X) + (4*X+3),?_⟩
  intro g j s hg hj
  obtain ⟨t,ht,bt⟩ := hq g j
  obtain ⟨u,hu,bu⟩ := SignedVectorWriter.signed j
  refine ⟨t+u+(1+2*(integer j).length+2),?_,?_⟩
  · simp only [field,ht,hu,RoutineRun.attached,mark,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def]
    rfl
  · rw [bits] at bu ⊢
    simp only [eval_add,eval_comp,eval_X,eval_mul,eval_ofNat,eval_one]
    refine Nat.add_le_add (Nat.add_le_add (bt.trans (evalMono _ ?_))
      (bu.trans (evalMono _ ?_))) ?_ <;> omega

end FlatnessBits.LevelMarks
