/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Arithmetic

/-! Compile a rounded update into scalar operations. Each use of a common
subexpression is billed as a fresh evaluation. Rows, centers and results
are materialized. The machine pays for copying out the stored entries. -/
namespace EllipsoidCut.Grid
open EncodingSize Cell
open scoped Matrix
variable {n : ℕ}

def image (E : State n) (a : Vec n) (i : Fin n) : Cell :=
  dot (read ∘ E.Q i) (read ∘ a)

def quad (E : State n) (a : Vec n) := dot (read ∘ a) (image E a)

def centerCell (t : ℕ) (E : State n) (a : Vec n) (i : Fin n) : Cell :=
  let r := root (4*precision n) (quad E a)
  let coeff := div (natural 1) (mul (add (natural n) (natural 1)) r)
  trunc (mesh n t) (sub (read (E.c i)) (mul coeff (image E a i)))

def matrixCell (t : ℕ) (E : State n) (a : Vec n) (i j : Fin n) : Cell :=
  let d := natural n
  let u := image E a
  let q := quad E a
  let k := div (neg (div (natural 2) (add d (natural 1)))) q
  let e := add (natural 1) (div (natural 1) (natural (precision n)))
  let dd := mul d d
  let f := mul (mul e e) (div dd (sub dd (natural 1)))
  let entry := mul f (add (read (E.Q i j)) (mul (mul k (u i)) (u j)))
  let value := trunc (mesh n t) entry
  if i = j then sub value (div d (natural (mesh n t))) else value

lemma image_eq (E : State n) (a : Vec n) (i : Fin n) :
    (image E a i).val = (E.Q *ᵥ a) i := by
  rw [image,dot_val]; rfl

lemma quad_eq (E : State n) (a : Vec n) :
    (quad E a).val = a ⬝ᵥ E.Q *ᵥ a := by
  simp only [quad,dot_val,image_eq]; rfl

lemma center_eq (t : ℕ) (E : State n) (a : Vec n) (i : Fin n) :
    (centerCell t E a i).val = (next t E a).c i := by
  simp [centerCell,root_val,quad_eq,image_eq,next,State.store_eq,center,natural,Cell.read]

lemma matrix_eq (t : ℕ) (E : State n) (a : Vec n) (i j : Fin n) :
    (matrixCell t E a i j).val = (next t E a).Q i j := by
  by_cases h : i = j <;>
    simp [matrixCell,quad_eq,image_eq,next,State.store_eq,rounded,shape,Matrix.vecMulVec,
      natural,Cell.read,neg,h,pow_two,mul_add]

def imageCap (n s : ℕ) := 2*(n*s+n*s)+3
def quadCap (n s : ℕ) := 2*(n*s+n*imageCap n s)+3
def scalarCap (n s : ℕ) := 100000*(s+imageCap n s+quadCap n s+1)

lemma cells_safe (t : ℕ) (E : State n) (a : Vec n) {s : ℕ}
    (hc : ∀ i, rational (E.c i) ≤ s)
    (hQ : ∀ i j, rational (E.Q i j) ≤ s)
    (ha : ∀ i, rational (a i) ≤ s)
    (hn : n+4*precision n+denominatorBits n (t+1)+5 ≤ s) :
    (∀ i, Safe (centerCell t E a i) (scalarCap n s)) ∧
    (∀ i j, Safe (matrixCell t E a i j) (scalarCap n s)) := by
  have hd : n.size+2 ≤ s := by have := Nat.size_le.mpr (Nat.lt_two_pow_self (n:=n)); omega
  have hp : (precision n).size+2 ≤ s := by
    have := Nat.size_le.mpr (Nat.lt_two_pow_self (n:=precision n)); omega
  have hr : (4*precision n).size+2 ≤ s := by
    have := Nat.size_le.mpr (Nat.lt_two_pow_self (n:=4*precision n)); omega
  have hm : (mesh n t).size+2 ≤ s := by have := Nat.size_le.mpr (mesh_small n t); omega
  have h1 : Safe (natural 1) s := (nat_safe (m:=1) (s:=3) (by decide)).weaken (by omega)
  have h2 : Safe (natural 2) s := (nat_safe (m:=2) (s:=4) (by decide)).weaken (by omega)
  have hu (i : Fin n) : Safe (image E a i) (imageCap n s) :=
    dot_safe (fun j => read_safe (hQ i j)) (fun j => read_safe (ha j))
  have hq : Safe (quad E a) (quadCap n s) := dot_safe (fun j => read_safe (ha j)) hu
  have hd1 := (nat_safe hd).add h1
  constructor
  · intro i
    have hcoef := h1.div (hd1.mul (hq.root hr))
    exact (((read_safe (hc i)).sub (hcoef.mul (hu i))).trunc hm).weaken
      (by unfold scalarCap; omega)
  · intro i j
    have hk := (h2.div hd1).neg.div hq
    have he := h1.add (h1.div (nat_safe hp))
    have hdd := (nat_safe hd).mul (nat_safe hd)
    have hf := (he.mul he).mul (hdd.div (hdd.sub h1))
    have hv := (hf.mul ((read_safe (hQ i j)).add ((hk.mul (hu i)).mul (hu j)))).trunc hm
    unfold matrixCell
    dsimp only
    split
    · exact (hv.sub ((nat_safe hd).div (nat_safe hm))).weaken (by unfold scalarCap; omega)
    · exact hv.weaken (by unfold scalarCap; omega)

/-- For p=4n(n+1), 4p and D=4np·4^(t+1), charge a padded register
calculation with two multiplications, an increment, and shifts. -/
def setup (n t : ℕ) :=
  let w := n+4*precision n+denominatorBits n (t+1)+5
  2*w^2 + 6*w

def put (x : Cell) := x.work + rational x.val

def step (t : ℕ) (E : State n) (a : Vec n) : State n × ℕ :=
  let c := Vector.ofFn (centerCell t E a)
  let Q := Vector.ofFn (fun i => Vector.ofFn (matrixCell t E a i))
  (⟨fun i => (c.get i).val, Matrix.of fun i j => ((Q.get i).get j).val⟩,
    setup n t + ((∑ i, put (c.get i)) + ∑ i, ∑ j, put ((Q.get i).get j)))

theorem step_eq (t : ℕ) (E : State n) (a : Vec n) : (step t E a).1 = next t E a := by
  simp only [step,Vector.get_ofFn,center_eq,matrix_eq]
  rfl

def stepInput (n B T A : ℕ) := width n B T + A + n + 4*precision n + denominatorBits n (T+1) + 5

def stepCost (n B T A : ℕ) :=
  let s := stepInput n B T A
  let w := scalarCap n s
  2*s^2+6*s + (n+1)*(n*(cap w + w))

lemma coord_bits (a : Vec n) (i : Fin n) : rational (a i) ≤ rationalVector a :=
  Finset.single_le_sum (s:=Finset.univ) (f:=fun j => rational (a j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem step_le {B t T A : ℕ} {E : State n} (h : Good B t E) (ht : t ≤ T)
    {a : Vec n} (ha : rationalVector a ≤ A) :
    (step t E a).2 ≤ stepCost n B T A := by
  let s := stepInput n B T A
  let w := scalarCap n s
  have hs : width n B t ≤ s := (width_mono ht n B).trans (by unfold s stepInput; omega)
  have hn : n+4*precision n+denominatorBits n (t+1)+5 ≤ s := by
    unfold s stepInput denominatorBits
    omega
  have hA : A ≤ s := by unfold s stepInput; omega
  obtain ⟨hc,hq⟩ := cells_safe t E a (fun i => (h.encoding.1 i).trans hs)
    (fun i j => (h.encoding.2 i j).trans hs) (fun i => (coord_bits a i).trans (ha.trans hA)) hn
  have hv {x : Cell} (hx : Safe x w) : put x ≤ cap w + w := Nat.add_le_add hx.2 hx.1
  have hc' : ∑ i, put (centerCell t E a i) ≤ n * (cap w + w) := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hv (hc i))
  have hq' (i : Fin n) : ∑ j, put (matrixCell t E a i j) ≤ n * (cap w + w) := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hv (hq i j))
  simp only [step,Vector.get_ofFn,stepCost]
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)) (Nat.mul_le_mul_left _ hn)
  · rw [Nat.succ_mul,add_comm]
    refine Nat.add_le_add ?_ hc'
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hq' i)

end EllipsoidCut.Grid
