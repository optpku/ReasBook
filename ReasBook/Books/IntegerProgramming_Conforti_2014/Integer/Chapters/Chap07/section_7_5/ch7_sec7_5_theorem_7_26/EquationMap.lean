/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ThinAxes

/-! Delete a pivot coordinate and reconstruct it from a verified equation.
The oracle is queried only on the affine graph. The chart here is
internal reduction data, not advice supplied to the family solver. -/
namespace EllipsoidCut.Grid.Eliminate
open EncodingSize FixedQuery Opaque
open scoped Matrix
variable {n m : ℕ}

structure Chart (n : ℕ) where
  i : Fin (n+1)
  a : Vec (n+1)
  b : ℚ

def Chart.Valid (h : Chart n) (P : Set (V (n+1))) :=
  h.a h.i ≠ 0 ∧ ∀ x ∈ P, realVec h.a ⬝ᵥ x = (h.b:ℝ)

def drop {K : Type*} (i : Fin (n+1)) (x : Fin (n+1) → K) : Fin n → K :=
  fun j => x (i.succAbove j)

lemma insert {K : Type*} (i : Fin (n+1)) (x : Fin (n+1) → K) :
    i.insertNth (α:=fun _ => K) (x i) (drop i x) = x :=
  Fin.insertNth_self_removeNth _ _

lemma split_dot (x y : V (n+1)) (i : Fin (n+1)) :
    x ⬝ᵥ y = x i*y i+drop i x ⬝ᵥ drop i y :=
  (Fin.add_sum_removeNth i (fun j => x j*y j)).symm

noncomputable def embed (h : Chart n) (y : V n) : V (n+1) :=
  let z := ((h.b:ℝ)-realVec (drop h.i h.a) ⬝ᵥ y)/(h.a h.i:ℝ)
  h.i.insertNth (α:=fun _ => ℝ) z y

lemma unembed (h : Chart n) (y : V n) : drop h.i (embed h y) = y := by
  ext j
  simp [drop,embed]

lemma cover {P : Set (V (n+1))} {h : Chart n} (hv : h.Valid P) {x : V (n+1)}
    (hx : x ∈ P) : embed h (drop h.i x) = x := by
  have hn : (h.a h.i:ℝ) ≠ 0 := by exact_mod_cast hv.1
  have he := hv.2 x hx
  rw [split_dot _ _ h.i] at he
  have hz : ((h.b:ℝ)-realVec (drop h.i h.a) ⬝ᵥ drop h.i x)/(h.a h.i:ℝ) = x h.i := by
    apply (div_eq_iff hn).mpr
    change (h.b:ℝ)-drop h.i (realVec h.a) ⬝ᵥ drop h.i x = x h.i * realVec h.a h.i
    linarith only [he]
  simp only [embed,hz,insert]

def reduced (h : Chart n) (P : Set (V (n+1))) := {y | embed h y ∈ P}

lemma reduced_eq {P : Set (V (n+1))} {h : Chart n} (hv : h.Valid P) :
    reduced h P = drop h.i '' P := by
  ext y
  constructor
  · intro hy; exact ⟨_,hy,unembed h y⟩
  · rintro ⟨x,hx,rfl⟩
    change embed h _ ∈ P
    rwa [cover hv hx]

def solveCell (h : Chart n) (q : Vec n) :=
  ((Cell.read h.b).sub (Cell.dot (Cell.read ∘ drop h.i h.a) (Cell.read ∘ q))).div (Cell.read (h.a h.i))

def extend (h : Chart n) (q : Vec n) : Vec (n+1) × ℕ :=
  let z := solveCell h q
  (h.i.insertNth (α:=fun _ => ℚ) z.val q,put z+rationalVector q+4*(n+1))

lemma extend_eq (h : Chart n) (q : Vec n) :
    realVec (extend h q).1 = embed h (realVec q) := by
  have he : (solveCell h q).val = (h.b-drop h.i h.a ⬝ᵥ q)/h.a h.i := by
    rw [solveCell,Cell.div_val,Cell.sub_val,Cell.dot_val]; rfl
  ext j
  cases j using Fin.succAboveCases h.i with
  | x => simp [realVec,extend,embed,he,cast_dot]
  | p j => simp [realVec,extend,embed]

def adjust (h : Chart n) (g : Vec (n+1)) (b a : ℚ) :=
  (Cell.read b).sub (((Cell.read (g h.i)).div (Cell.read (h.a h.i))).mul (Cell.read a))

def changeRow (h : Chart n) (g : Vec (n+1)) (b : ℚ) :=
  let w := Vector.ofFn (fun j => adjust h g (drop h.i g j) (drop h.i h.a j))
  let z := adjust h g b h.b
  ((fun j => (w.get j).val,z.val), (∑ j, put (w.get j))+put z+8*(n+1))

lemma adjusted (h : Chart n) (g : Vec (n+1)) (b a : ℚ) :
    ((adjust h g b a).val:ℝ) = (b:ℝ)-(g h.i:ℝ)/(h.a h.i:ℝ)*a := by
  simp [adjust,Cell.read]

lemma identity (h : Chart n) (g : Vec (n+1)) (b : ℚ) (y : V n) :
    realVec (changeRow h g b).1.1 ⬝ᵥ y-((changeRow h g b).1.2:ℝ) =
      realVec g ⬝ᵥ embed h y-(b:ℝ) := by
  let w := (g h.i:ℝ)/(h.a h.i:ℝ)
  have he : realVec (changeRow h g b).1.1 =
      drop h.i (realVec g)-w • realVec (drop h.i h.a) := by
    ext j
    change ((_ : ℚ):ℝ) = _
    simp only [changeRow,Vector.get_ofFn,adjusted,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  have hb : ((changeRow h g b).1.2:ℝ) = (b:ℝ)-w*h.b := adjusted _ _ _ _
  rw [he,hb,sub_dotProduct,smul_dotProduct,smul_eq_mul,split_dot _ (embed h y) h.i,unembed]
  have hz : embed h y h.i = ((h.b:ℝ)-realVec (drop h.i h.a) ⬝ᵥ y)/(h.a h.i:ℝ) := by
    simp [embed]
  rw [hz,show realVec g h.i = (g h.i:ℝ) from rfl]
  unfold w
  simp only [div_eq_mul_inv]
  ring

lemma transfer (h : Chart n) (g : Vec (n+1)) (b : ℚ) (y : V n) :
    realVec (changeRow h g b).1.1 ⬝ᵥ y ≤ ((changeRow h g b).1.2:ℝ) ↔
      realVec g ⬝ᵥ embed h y ≤ (b:ℝ) := by
  rw [← sub_nonpos,identity,sub_nonpos]

end EllipsoidCut.Grid.Eliminate
