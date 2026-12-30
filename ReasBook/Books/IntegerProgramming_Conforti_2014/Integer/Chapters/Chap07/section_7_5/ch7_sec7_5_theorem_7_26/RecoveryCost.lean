/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.UniformCost

/-! Bit costs for recovery by continued fractions. At each proper descent
both endpoint denominators decrease. The return path updates an integer
pair, whose bit length grows additively, even for large quotients. -/
namespace EllipsoidCut.Grid
open EncodingSize
open scoped Matrix

def Tiny (s : ℕ) (q : ℚ) := q.num.natAbs.size ≤ s ∧ q.den.size ≤ s

lemma tiny_of_size {s : ℕ} {q : ℚ} (h : rational q ≤ s) : Tiny s q := by
  rw [rational_eq] at h
  exact ⟨by omega,by omega⟩

lemma Tiny.size {s : ℕ} {q : ℚ} (h : Tiny s q) : rational q ≤ 2*s+1 := by
  rw [rational_eq]
  obtain ⟨_,_⟩ := h
  omega

lemma reciprocal_small {s : ℕ} {q : ℚ} (h : Tiny s q) (k : ℤ)
    (hp : 0 < q-k) (hu : q-k < 1) :
    Tiny s (q-k)⁻¹ ∧ (q-k)⁻¹.den < q.den := by
  have h0 := Rat.num_pos.mpr hp
  have hd := (q-k).den_pos
  have ht : ((q-k).num:ℚ) < (q-k).den := by
    rw [← Rat.den_mul_eq_num]
    exact mul_lt_of_lt_one_right (by positivity) hu
  have hn : (q-k).num.natAbs < q.den := by
    have he : (q-k).num < ((q-k).den:ℤ) := by exact_mod_cast ht
    rw [Rat.sub_intCast_den] at he
    omega
  simp only [Tiny,Rat.num_inv,Rat.den_inv,Int.sign_eq_one_of_pos h0,one_mul,
    Int.natAbs_natCast,if_neg h0.ne',Rat.sub_intCast_den]
  exact ⟨⟨h.2,(Nat.size_le_size hn.le).trans h.2⟩,hn⟩

lemma add_width {x y : ℤ} {s : ℕ} (hx : x.natAbs.size ≤ s) (hy : y.natAbs.size ≤ s) :
    (x+y).natAbs.size ≤ s+1 := by
  rw [Nat.size_le] at hx hy ⊢
  rw [pow_succ]
  have h := Int.natAbs_add_le x y
  omega

lemma Tiny.ceil {s : ℕ} {q : ℚ} (h : Tiny s q) : ⌈q⌉.natAbs.size ≤ s := by
  rw [Rat.ceil_def',Int.natAbs_neg]
  apply (Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)).trans
  simpa using h.1

def pairBits (s f : ℕ) := (f+1)*(s+3)

def pairOK (s : ℕ) : Option (ℤ × ℤ) → Prop
  | none => True
  | some (p,q) => p.natAbs.size ≤ s ∧ q.natAbs.size ≤ s

/-- Ceiling by division, integer-to-rational comparison by one product;
two more products for p-kq, followed by exchanges of numerator/denominator.
Subtracting an integer from a reduced fraction preserves the denominator. -/
def forward (l r : ℚ) (descend : Bool) :=
  let w := rational l + rational r + 4
  2*w^2 + 5*w + if descend then 2*w^2 + 8*w else 0

def backward (k : ℤ) : Option (ℤ × ℤ) → ℕ
  | none => 1
  | some (p,q) =>
    let w := k.natAbs.size + p.natAbs.size + q.natAbs.size + 4
    w^2 + 5*w

def fractions : ℕ → ℚ → ℚ → Option (ℤ × ℤ) × ℕ
  | 0, _, _ => (none,1)
  | f+1, l, r =>
    let a := ⌈l⌉
    if (a:ℚ) ≤ r then (some (a,1),forward l r false) else
      let k := a-1
      let z := fractions f (r-k)⁻¹ (l-k)⁻¹
      (z.1.map (fun (p,q) => (k*p+q,p)),forward l r true + z.2 + backward k z.1)

def forwardCap (s : ℕ) := 4*(4*s+6)^2 + 13*(4*s+6)
def backCap (s F : ℕ) :=
  let w := s+1+pairBits s F+pairBits s F+4
  w^2+5*w

lemma forward_le {l r : ℚ} {s : ℕ} (hl : Tiny s l) (hr : Tiny s r) (b : Bool) :
    forward l r b ≤ forwardCap s := by
  have hw : rational l+rational r+4 ≤ 4*s+6 := by have := hl.size; have := hr.size; omega
  have hh := Nat.pow_le_pow_left hw 2
  cases b <;> simp only [forward,forwardCap,Bool.false_eq_true,if_false,if_true] <;> omega

lemma pair_step {s f F : ℕ} {k : ℤ} (h : k.natAbs.size ≤ s+1) (hf : f ≤ F)
    {p : Option (ℤ × ℤ)} (hp : pairOK (pairBits s f) p) :
    pairOK (pairBits s (f+1)) (p.map (fun (u,d) => (k*u+d,u))) ∧ backward k p ≤ backCap s F := by
  have hu : pairBits s f ≤ pairBits s F :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ hf)
  have he : pairBits s (f+1) = pairBits s f + (s+3) := Nat.succ_mul _ _
  cases p with
  | none => exact ⟨trivial,by simp only [backward,backCap]; omega⟩
  | some p =>
    obtain ⟨u,d⟩ := p
    obtain ⟨h1,h2⟩ := hp
    have hm : (k*u).natAbs.size ≤ s+1+pairBits s f := by
      rw [Int.natAbs_mul]
      exact (Cell.size_prod _ _).trans (Nat.add_le_add h h1)
    have ha := add_width hm (show d.natAbs.size ≤ s+1+pairBits s f by omega)
    refine ⟨⟨by omega,by omega⟩,?_⟩
    have hw : k.natAbs.size+u.natAbs.size+d.natAbs.size+4 ≤ s+1+pairBits s F+pairBits s F+4 :=
      by omega
    exact Nat.add_le_add (Nat.pow_le_pow_left hw _) (Nat.mul_le_mul_left _ hw)

theorem fractions_spec (f : ℕ) {s F : ℕ} (hf : f ≤ F) {l r : ℚ}
    (hl : Tiny s l) (hr : Tiny s r) (ho : l ≤ r) :
    (fractions f l r).1 = interval f l r ∧
    pairOK (pairBits s f) (fractions f l r).1 ∧
    (fractions f l r).2 ≤ 1+f*(forwardCap s+backCap s F) := by
  induction f generalizing l r with
  | zero => exact ⟨rfl,trivial,by simp [fractions]⟩
  | succ f ih =>
    rw [fractions,interval,Nat.succ_mul f]
    dsimp only
    split
    · have hs : s+1 ≤ pairBits s (f+1) := by
        unfold pairBits
        rw [Nat.succ_mul]
        omega
      exact ⟨rfl,⟨hl.ceil.trans (by omega),by simp only [Int.natAbs_one,Nat.size_one]; omega⟩,
        (forward_le hl hr false).trans (by omega)⟩
    · rename_i h
      let k := ⌈l⌉-1
      have hkl : 0 < l-k := by unfold k; push_cast; linarith [Int.ceil_lt_add_one l]
      have hkr : r-k < 1 := by unfold k; push_cast; linarith
      have hk : k.natAbs.size ≤ s+1 := by
        have hc := hl.ceil
        rw [Nat.size_le] at hc ⊢
        rw [pow_succ]
        unfold k
        omega
      have hkr' : 0 < r-k := by linarith
      have hkl' : l-k < 1 := by linarith
      obtain ⟨he,hp,hc⟩ := ih (by omega) (reciprocal_small hr k hkr' hkr).1
        (reciprocal_small hl k hkl hkl').1 (inv_anti₀ hkl (by linarith))
      obtain ⟨ha,hb⟩ := pair_step hk (show f ≤ F by omega) hp
      refine ⟨congrArg (Option.map _) he,ha,?_⟩
      exact (Nat.add_le_add (Nat.add_le_add (forward_le hl hr true) hc) hb).trans (by omega)

end EllipsoidCut.Grid

namespace EllipsoidCut.Grid
open EncodingSize
open scoped Matrix
variable {n : ℕ}

def zread (z : ℤ) := Cell.read (z:ℚ)
lemma zsafe {z : ℤ} {s : ℕ} (h : z.natAbs.size ≤ s) : Cell.Safe (zread z) (s+2) := by
  apply Cell.read_safe
  rw [rational_eq,Rat.num_intCast,Rat.den_intCast,Nat.size_one]
  omega

def SizeQ (W : ℕ) (r : Option ℚ) := ∀ x ∈ r, rational x ≤ W

def finish (k : ℤ) : Option (ℤ × ℤ) → Option ℚ × ℕ
  | none => (none,1)
  | some (p,q) =>
    let r := Cell.add (Cell.div (zread p) (zread q)) (zread k)
    (some r.val,put r)

def finalWidth (s p : ℕ) := 4*((2*(p+2+(p+2)+2)+3)+(s+2))+15
lemma finish_spec {k : ℤ} {s p : ℕ} (hk : k.natAbs.size ≤ s)
    {out : Option (ℤ × ℤ)} (hp : pairOK p out) :
    (finish k out).1 = out.map (fun (u,d) => u/(d:ℚ)+k) ∧
    SizeQ (finalWidth s p) (finish k out).1 ∧
    (finish k out).2 ≤ 1+Cell.cap (finalWidth s p)+finalWidth s p := by
  cases out with
  | none => exact ⟨rfl,by simp [finish,SizeQ],by simp only [finish]; omega⟩
  | some pair =>
    obtain ⟨u,d⟩ := pair
    have h := ((zsafe (z:=u) hp.1).div (zsafe (z:=d) hp.2)).add (zsafe hk)
    refine ⟨by simp [finish,zread,Cell.read],?_,?_⟩
    · intro x hx
      cases hx
      exact h.1
    · exact (Nat.add_le_add h.2 h.1).trans (by unfold finalWidth; omega)

def offset (l : ℚ) := ⌊l⌋-1

lemma offset_size {l : ℚ} {s : ℕ} (hl : rational l ≤ s) :
    (offset l).natAbs.size ≤ s+1 := by
  have h : (⌊l⌋:ℤ).natAbs.size ≤ s := by
    rw [Rat.floor_def']
    exact (Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)).trans (tiny_of_size hl).1
  rw [Nat.size_le] at h ⊢
  rw [pow_succ]
  unfold offset
  omega

def shiftWidth (s : ℕ) := 4*(s+(s+1+2)+2)+15
def shiftCost (s : ℕ) := (s+2)^2+3*(s+2) + 2*Cell.cap (shiftWidth s)
def restoreWidth (s D : ℕ) := finalWidth (s+1) (pairBits (shiftWidth s) (depth D))
def restoreCost (s D : ℕ) :=
  let w := shiftWidth s
  let W := restoreWidth s D
  shiftCost s + (1+depth D*(forwardCap w+backCap w (depth D))) + (1+Cell.cap W+W)

def restore (D : ℕ) (l r : ℚ) :=
  let k := offset l
  let w := rational l+2
  let a := Cell.sub (Cell.read l) (zread k)
  let b := Cell.sub (Cell.read r) (zread k)
  let z := fractions (depth D) a.val b.val
  let v := finish k z.1
  (v.1,(w^2+3*w + (a.work+b.work)) + z.2 + v.2)

theorem restore_spec (D : ℕ) {l r : ℚ} {s : ℕ} (hl : rational l ≤ s) (hr : rational r ≤ s)
    (ho : l ≤ r) :
    (restore D l r).1 = recover D l r ∧
    SizeQ (restoreWidth s D) (restore D l r).1 ∧
    (restore D l r).2 ≤ restoreCost s D := by
  let k := offset l
  let a := Cell.sub (Cell.read l) (zread k)
  let b := Cell.sub (Cell.read r) (zread k)
  have hk := offset_size hl
  have ha : Cell.Safe a (shiftWidth s) := (Cell.read_safe hl).sub (zsafe hk)
  have hb : Cell.Safe b (shiftWidth s) := (Cell.read_safe hr).sub (zsafe hk)
  have he : a.val ≤ b.val := by
    simp only [a,b,Cell.sub_val]
    exact sub_le_sub ho le_rfl
  obtain ⟨hz,hp,hc⟩ := fractions_spec (depth D) le_rfl (tiny_of_size ha.1) (tiny_of_size hb.1) he
  obtain ⟨hv,hw,hb'⟩ := finish_spec hk hp
  refine ⟨?_,hw,Nat.add_le_add (Nat.add_le_add ?_ hc) hb'⟩
  · change (finish k (fractions (depth D) a.val b.val).1).1 = _
    rw [hv,hz]
    simp only [a,b,Cell.sub_val,Cell.read,zread,k,offset,recover]
  · have hh := Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add_right hl 2) 2)
      (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hl 2))
    exact Nat.add_le_add hh ((Nat.add_le_add ha.2 hb.2).trans (by rw [two_mul]))

def endpointCell (D : ℕ) (l : ℚ) :=
  Cell.add (Cell.read l) (Cell.div (Cell.natural 1) (Cell.natural (2^(2*D+1))))

lemma endpoint_val (D : ℕ) (l : ℚ) : (endpointCell D l).val = l + margin D := by
  simp only [endpointCell,Cell.add_val,Cell.div_val,Cell.natural,Cell.read,margin]
  push_cast
  rw [pow_succ, Nat.mul_comm 2 D, pow_mul,mul_comm _ (2:ℚ)]

def endpointWidth (s D : ℕ) := 4*(s+(2*(3+(2*D+1+1+2)+2)+3))+15
lemma endpoint_safe (D : ℕ) {l : ℚ} {s : ℕ} (hl : rational l ≤ s) :
    Cell.Safe (endpointCell D l) (endpointWidth s D) := by
  exact (Cell.read_safe hl).add ((Cell.nat_safe (m:=1) (s:=3) (by decide)).div
    (Cell.nat_safe (m:=2^(2*D+1)) (by rw [Nat.size_pow])))

def post (D : ℕ) (c y : Vec n) :=
  let l := QueryBits.dot c y
  let r := endpointCell D l.1
  let z := restore D l.1 r.val
  (z.1, l.2 + (2*D+2) + r.work + z.2)

def stopWidth (C Q D : ℕ) := endpointWidth (2*(C+Q)+3) D
def postCost (C Q D : ℕ) :=
  QueryBits.bound (C+Q) + (2*D+2) + Cell.cap (stopWidth C Q D) + restoreCost (stopWidth C Q D) D

theorem post_spec (D : ℕ) {c y : Vec n} {C Q : ℕ} (hc : rationalVector c ≤ C)
    (hy : rationalVector y ≤ Q) :
    (post D c y).1 = recover D (c ⬝ᵥ y) ((c ⬝ᵥ y) + margin D) ∧
    SizeQ (restoreWidth (stopWidth C Q D) D) (post D c y).1 ∧
    (post D c y).2 ≤ postCost C Q D := by
  let l := QueryBits.dot c y
  have hl : rational l.1 ≤ 2*(C+Q)+3 := (QueryBits.dot_size_le c y).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add hc hy)) _)
  have he := endpoint_safe D hl
  have hx : l.1 ≤ (endpointCell D l.1).val := by
    rw [endpoint_val]
    exact le_add_of_nonneg_right (by unfold margin; positivity)
  obtain ⟨hz,hs,hw⟩ := restore_spec D (hl.trans (show _ ≤ stopWidth C Q D by
    unfold stopWidth endpointWidth; omega)) he.1 hx
  have hd := (QueryBits.dot_cost_le c y).trans (QueryBits.bound_mono (Nat.add_le_add hc hy))
  refine ⟨hz.trans ?_,hs,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hd _) he.2) hw⟩
  rw [endpoint_val,show l.1 = c ⬝ᵥ y from QueryBits.dot_eq _ _]

end EllipsoidCut.Grid
