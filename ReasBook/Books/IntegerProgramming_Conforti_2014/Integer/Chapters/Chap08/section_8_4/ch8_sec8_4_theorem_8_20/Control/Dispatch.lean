/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Control.Clock

namespace CuttingStockProblem.Cells820.Control
open Polynomial
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

/-- A fixed read-only linked program table. The first entry is the
dimension-zero solver. No application of the bank function during lookup. -/
abbrev Deck := Kernel × List Kernel

def deck : Deck := (bank 0,List.ofFn (fun i : Fin (maxDim m) => bank i.succ))

def fetch : ℕ → Deck → Kernel × ℕ
  | 0,(e,_) => (e,1)
  | _+1,(e,[]) => (e,1)
  | i+1,(_,e::l) => let r := fetch i (e,l); (r.1,r.2+1)

lemma fetch_eq (i : ℕ) (d : Deck) (e : Kernel) (h : (d.1::d.2)[i]? = some e) :
    fetch i d = (e,i+1) := by
  induction i generalizing d with
  | zero =>
    obtain ⟨a,l⟩ := d
    simp at h
    simp [fetch,h]
  | succ i ih =>
    obtain ⟨a,_|⟨b,l⟩⟩ := d
    · simp at h
    · simp only [List.getElem?_cons_succ] at h
      rw [fetch,ih (b,l) h]

/-- Decode a binary count into marks by doubling the tail and inserting
its low bit. Each push traverses the specified number of marks. -/
def marks (x : ℕ) : ℕ × ℕ :=
  if x = 0 then (0,1)
  else
    let t := marks (x/2)
    let r := push t.1 t.1
    (if x%2 = 0 then r.1 else r.1+1,t.2+r.2+1)
termination_by x
decreasing_by omega

theorem marks_spec (x : ℕ) : (marks x).1 = x ∧ (marks x).2 ≤ 3*x+1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [marks]
    split
    · simp only; omega
    · obtain ⟨hv,ht⟩ := ih (x/2) (by omega)
      simp only [hv,push_eq]
      split <;> omega

/-- No access to the binary residual count in dimension zero.
The type dimension m is a fixed unary parameter of the controller. -/
def residual (m x : ℕ) : ℕ × ℕ :=
  if m = 0 then (0,1)
  else
    let t := marks x
    let r := times t.1 m
    (r.1,t.2+r.2+1)

theorem residual_spec (m x : ℕ) :
    (residual m x).1 = x*m ∧ (residual m x).2 ≤ 4*(x*m)+2*m+3 := by
  unfold residual
  split
  · subst m; simp
  · obtain ⟨hv,ht⟩ := marks_spec x
    have hx : x ≤ x*m := Nat.le_mul_of_pos_right _ (by omega)
    simp only [hv,times_eq,Nat.mul_add,Nat.mul_comm m x]
    exact ⟨trivial,by omega⟩

def dispatch (d : Deck) (q : Job p) : Kernel × ℕ :=
  let a := count q.1
  let b := residual m q.2
  let i := push b.1 a.1
  let e := fetch i.1 d
  (e.1,a.2+b.2+i.2+e.2+1)

def dispatchLimit (m : ℕ) := 5 * maxDim m + 2*m + 7

theorem dispatch_spec (q : Job p) (hq : dim p q ≤ maxDim m) :
    (dispatch p (deck bank) q).1 = selectKernel p bank q ∧
    (dispatch p (deck bank) q).2 ≤ dispatchLimit m := by
  have get : ((deck bank).1 :: (deck bank).2)[dim p q]? = some (selectKernel p bank q) := by
    have h : (deck bank).1 :: (deck bank).2 = List.ofFn bank := by
      rw [List.ofFn_succ]; rfl
    rw [h,List.getElem?_eq_getElem (by simpa using Nat.lt_succ_of_le hq)]
    simp only [List.getElem_ofFn,selectKernel,min_eq_left hq]
  have hh := fetch_eq _ _ _ get
  obtain ⟨hv,ht⟩ := residual_spec m q.2
  have he : q.2*m + q.1.length = dim p q := Nat.add_comm _ _
  simp only [dispatch,count_eq,hv,push_eq,he,hh,dispatchLimit]
  unfold dim at *
  exact ⟨trivial,by omega⟩

lemma certified_for (ok : Certified bank) (q : Job p) (hq : dim p q ≤ maxDim m) :
    (selectKernel p bank q).certified (dim p q) := by
  have h := ok ⟨min (dim p q) (maxDim m),Nat.lt_succ_of_le (min_le_right _ _)⟩
  change (selectKernel p bank q).certified (min (dim p q) (maxDim m)) at h
  rwa [min_eq_left hq] at h

/-- One invocation. Share the input bits and the program handle. Count
dispatch, reading the input for the clock, constructing the clock and
handoffs to the encoder, solver, parser and caller. Only the solver's
own executed instruction count is kept in the second result field. -/
def launch (d : Deck) (B : ℕ) (q : Job p) : Option (Option p.Table × ℕ × ℕ) := do
  let e := dispatch p d q
  let bits := payload p q B
  let b := count bits
  let f := deadline b.1 e.1.terms
  let (out,k) ← FlatnessBits.run e.1.code bits f.1
  let a ← parse p q B out
  return (a,k,e.2+b.2+f.2+4)

noncomputable def perKernel (S : Polynomial ℕ) (e : Kernel) :=
  clockCost S e.terms + (e.terms.map fun t => C t.2 * S^t.1).sum

noncomputable def perCall (S : Polynomial ℕ) :=
  C (dispatchLimit m) + (S + C 1) + (∑ i, perKernel S (bank i)) + C 4

lemma kernel_limit (S : Polynomial ℕ) (L b : ℕ) (hb : b ≤ S.eval L) (e : Kernel) :
    (deadline b e.terms).2 + e.fuel b ≤ (perKernel S e).eval L := by
  rw [perKernel,eval_add]
  apply Nat.add_le_add (deadline_spec S b L hb e.terms).2
  unfold Kernel.fuel
  induction e.terms with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons,List.sum_cons,eval_add,eval_mul,eval_C,eval_pow]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)) ih

theorem launch_spec (ok : Certified bank) (S : Polynomial ℕ) (L B : ℕ)
    (q : Job p) (hq : dim p q ≤ maxDim m) (hb : (payload p q B).length ≤ S.eval L) :
    ∃ a k w, launch p (deck bank) B q = some (a,k,w) ∧
      call p q B (selectKernel p bank q) = some (a,k) ∧ 0 < k ∧
      w+k ≤ (perCall bank S).eval L ∧ Answer p q B a := by
  let b := (payload p q B).length
  let e := selectKernel p bank q
  obtain ⟨a,k,hk,hk0,hcost,ha⟩ := call_spec p q B e (certified_for p bank ok q hq)
  obtain ⟨he,hw⟩ := dispatch_spec p bank q hq
  have hf : (deadline b e.terms).1 = e.fuel b := (deadline_spec S b L hb _).1
  refine ⟨a,k,(dispatch p (deck bank) q).2+(b+1)+(deadline b e.terms).2+4,?_,hk,hk0,?_,ha⟩
  · have eq : launch p (deck bank) B q =
        (call p q B e).map (fun r => (r.1,r.2,(dispatch p (deck bank) q).2+
          (b+1)+(deadline b e.terms).2+4)) := by
      unfold launch call
      simp only [count_eq,he,show selectKernel p bank q = e from rfl,
        show (payload p q B).length = b from rfl,hf]
      cases FlatnessBits.run e.code (payload p q B) (e.fuel b) with
      | none => rfl
      | some v => cases h : parse p q B v.1 <;> simp [h]
    rw [eq,hk]; rfl
  · unfold perCall
    rw [eval_add,eval_add,eval_add,eval_C,eval_add,eval_C,eval_finsetSum,eval_C]
    have hsum : (perKernel S e).eval L ≤ ∑ i, (perKernel S (bank i)).eval L :=
      Finset.single_le_sum (f := fun i => (perKernel S (bank i)).eval L)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ
          (⟨min (dim p q) (maxDim m),Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (maxDim m+1)))
    have hlim := (kernel_limit S L b hb e).trans hsum
    change k ≤ e.fuel b at hcost
    change b ≤ S.eval L at hb
    omega

end CuttingStockProblem.Cells820.Control
