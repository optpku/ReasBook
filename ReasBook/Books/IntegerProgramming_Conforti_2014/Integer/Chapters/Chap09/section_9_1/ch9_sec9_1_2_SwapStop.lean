/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SwapLoop

/-! Run the textbook rounds to the first successful adjacent test.
The least number of rounds is used only as a termination proof. -/
namespace FlatnessBits.SwapStop
open Conforti96 SwapLoop MatrixWrite
variable {n : ℕ} {B : RationalBasis n} {xs ys zs : Bits} {m s t u : ℕ}

def Stops (B : RationalBasis n) (xs : Bits) :=
  ∃ m, (loop B m xs).isSome = true

noncomputable def rank (h : Stops B xs) := Nat.find h

theorem later (h : Stops B xs) (he : step B xs = some (ys,true,t)) :
    ∃ k, (loop B k ys).isSome = true ∧ k < rank h := by
  have hk : (loop B (rank h) xs).isSome = true := Nat.find_spec h
  cases e : rank h with
  | zero => simp [e,loop] at hk
  | succ k =>
    refine ⟨k,?_,Nat.lt_succ_self k⟩
    rw [e,loop,he] at hk
    cases hr : loop B k ys <;> simp_all

theorem tail (h : Stops B xs) (he : step B xs = some (ys,true,t)) : Stops B ys := by
  obtain ⟨k,hk,_⟩ := later h he
  exact ⟨k,hk⟩

theorem drops (h : Stops B xs) (he : step B xs = some (ys,true,t)) :
    rank (tail h he) < rank h := by
  obtain ⟨k,hk,hl⟩ := later h he
  exact lt_of_le_of_lt (Nat.find_min' (tail h he) hk) hl

theorem valid (h : Stops B xs) (he : step B xs = none) : False := by
  obtain ⟨_ | k,hk⟩ := h
  · contradiction
  simp [loop,he] at hk

def follow (B : RationalBasis n) (xs : Bits) (h : Stops B xs) (a c : ℕ) :
    Bits × ℕ × ℕ :=
  match he : step B xs with
  | none => (valid h he).elim
  | some (z,false,v) => (z,a,c+v)
  | some (z,true,v) => follow B z (tail h he) (a+1) (c+v)
termination_by rank h
decreasing_by exact drops h he

theorem agrees (h : Stops B xs) (e : loop B m xs = some (ys,s,t)) (a c : ℕ) :
    follow B xs h a c = (ys,a+s,c+t) := by
  induction m generalizing xs s t a c with
  | zero => contradiction
  | succ m ih =>
    rw [follow]
    split
    · rename_i he
      exact (valid h he).elim
    · rename_i z v he
      simp [loop,he] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      rfl
    · rename_i z v he
      cases hz : loop B m z with
      | none => simp [loop,he,hz] at e
      | some p =>
        obtain ⟨y,j,k⟩ := p
        simp [loop,he,hz] at e
        obtain ⟨rfl,rfl,rfl⟩ := e
        rw [ih (tail h he) hz,Nat.add_assoc,Nat.add_assoc,Nat.add_comm 1]

open PrintedRun (limit)
open RestoreSize Polynomial

theorem initial (B : RationalBasis n) : Stops B (emit (1 : Change n)).1 := by
  obtain ⟨p,hp⟩ := PrintedLength.polynomial
  obtain ⟨V,k,_,he,_⟩ := PrintedRun.finished B
  let w := p.eval B.encodingSize + matrixSize (1 : Change n)
  obtain ⟨g,hg₀⟩ := SweepCharge.exists_bound
  obtain ⟨a,ha⟩ := FieldsTriple.certified
  obtain ⟨t,ht,_⟩ := simulate B g hg₀ a (ha B) w
    (fun V hv h g ↦ (hp B V hv h g).trans (Nat.le_add_right _ _))
    (limit B) 1 (by simp) le_rfl (Nat.le_add_left _ _) he
  rw [(WriteLoop.emit_bound (1 : Change n) le_rfl).1]
  exact ⟨limit B,by rw [ht]; rfl⟩

def run (B : RationalBasis n) :=
  let a := emit (1 : Change n)
  follow B a.1 (initial B) 0 a.2

theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d),
    ∃ V s t, ∃ hv : IsUnit (Matrix.det (V : Change d)),
      run A = (enc V,s,t) ∧ (enc V).length < t ∧ s < limit A ∧
      t ≤ p.eval A.encodingSize ∧
      basis_reduction_condition_i (A.basisAfterUnimodular V hv) ∧
      Stable (A.basisAfterUnimodular V hv) ∧
      (EuclideanSpace.equiv (Fin d) ℝ).symm ''
        matrix_generated_lattice (A.basisMatrix.map (Rat.castHom ℝ)) =
        Submodule.span ℤ (Set.range (A.basisAfterUnimodular V hv)) := by
  obtain ⟨p,hp⟩ := PrintedLength.polynomial
  obtain ⟨q,hq⟩ := PrintedUniform.certified
  let w := p + 2*X*X
  let r : Polynomial ℕ := 3*(((X+(X+4*X))*X)*X+1)
  let z := (QueueBuild.limit SignedOutput.bound).comp (2*w)
  obtain ⟨g,hg₀⟩ := SweepCharge.exists_bound
  obtain ⟨a,ha⟩ := FieldsTriple.certified
  let b := 4*w + a.comp (X+w)
  obtain ⟨c,hcp⟩ := SweepCharge.lift g q
  refine ⟨z + (c+r*b),?_⟩
  intro d A
  let l := A.encodingSize
  have hn : d ≤ l := PrintedLength.dimension A
  have hr : limit A ≤ r.eval l := by
    simp only [r,eval_mul,eval_add,eval_ofNat,eval_one,eval_X,PrintedRun.limit]
    gcongr
  have hi : matrixSize (1 : Change d) ≤ w.eval l := by
    simp only [w,eval_add,eval_mul,eval_ofNat,eval_X]
    exact (PrintedUniform.identity A).trans (Nat.le_add_left _ _)
  have hz : z.eval l = (QueueBuild.limit SignedOutput.bound).eval (2*w.eval l) := by
    simp only [z,eval_comp,eval_mul,eval_ofNat]
  have hb : overhead A.encodingSize (w.eval l) a ≤ b.eval l := by
    simp only [overhead,b,eval_add,eval_mul,eval_ofNat,eval_comp,eval_X,l,le_refl]
  obtain ⟨V,k,hv,he,hl,hs,hf,hg⟩ := PrintedRun.finished A
  have hw : p.eval l ≤ w.eval l := by unfold w; rw [eval_add]; exact Nat.le_add_right _ _
  obtain ⟨t,ht,lt,bt⟩ := simulate A g hg₀ a (ha A) (w.eval l)
    (fun V hv h g ↦ (hp A V hv h g).trans hw)
    (limit A) 1 (by simp) le_rfl hi he
  obtain ⟨hi',hu⟩ := WriteLoop.emit_bound _ hi
  have hc : (emit (1 : Change d)).1 = enc (1 : Change d) := congrArg Prod.fst hi'
  rw [← hc] at ht
  refine ⟨V,k,(emit (1 : Change d)).2+t,hv,?_,lt.trans_le (Nat.le_add_left _ _),hl,?_,hs,hf,hg⟩
  · simpa only [run,Nat.zero_add] using agrees (initial A) ht 0 (emit (1 : Change d)).2
  · rw [eval_add,eval_add,eval_mul (p := r)]
    refine Nat.add_le_add (hz.symm ▸ hu) (bt.trans (Nat.add_le_add ?_ (Nat.mul_le_mul hr hb)))
    exact hcp _ _ (hq A)

end FlatnessBits.SwapStop
