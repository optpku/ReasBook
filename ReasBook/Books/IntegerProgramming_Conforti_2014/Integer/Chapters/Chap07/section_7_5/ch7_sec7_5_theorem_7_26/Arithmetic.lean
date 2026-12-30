/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Storage

/-! Bit model for a single finite precision update. All rational products and
sums below use the existing signed dot-product machine, including reduction.
An inverse exchanges numerator and denominator with a sign and zero scan.
A signed floor uses one long division. -/
namespace EllipsoidCut.Grid
open EncodingSize
open scoped Matrix
variable {n : ℕ}

structure Cell where
  val : ℚ
  work : ℕ

namespace Cell

def cap (s : ℕ) := s * QueryBits.bound s

def Safe (x : Cell) (s : ℕ) := rational x.val ≤ s ∧ x.work ≤ cap s

lemma cap_mono : Monotone cap := fun _ _ h => Nat.mul_le_mul h (QueryBits.bound_mono h)
lemma Safe.weaken {x : Cell} {s t : ℕ} (h : Safe x s) (hst : s ≤ t) : Safe x t :=
  ⟨h.1.trans hst,h.2.trans (cap_mono hst)⟩

lemma cap_add (a b : ℕ) : cap a + cap b ≤ cap (a+b) := by
  unfold cap
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (QueryBits.bound_mono (by omega)))
    (Nat.mul_le_mul_left _ (QueryBits.bound_mono (by omega)))

lemma cap_extra {a b t : ℕ} (h : a+1 ≤ t) (hb : b ≤ t) :
    cap a + QueryBits.bound b ≤ cap t := by
  apply le_trans _ (Nat.mul_le_mul_right (QueryBits.bound t) h)
  rw [Nat.succ_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (QueryBits.bound_mono (by omega)))
    (QueryBits.bound_mono hb)

def read (x : ℚ) : Cell := ⟨x,rational x⟩

lemma read_safe {x : ℚ} {s : ℕ} (h : rational x ≤ s) : Safe (read x) s := by
  exact ⟨h,h.trans (Nat.le_mul_of_pos_right _ (by unfold QueryBits.bound; positivity))⟩

def natural (m : ℕ) := read (m:ℚ)

lemma nat_safe {m s : ℕ} (h : m.size + 2 ≤ s) : Safe (natural m) s := by
  apply read_safe
  simpa [rational_eq,Nat.size_one] using h

def neg (x : Cell) : Cell := ⟨-x.val,x.work + rational x.val⟩
def recip (x : Cell) : Cell := ⟨x.val⁻¹,x.work + 2*rational x.val⟩
def fl (x : Cell) : Cell :=
  let w := rational x.val + 2
  ⟨((x.val.num / (x.val.den:ℤ) : ℤ) : ℚ),x.work + (w^2 + 2*w)⟩

lemma neg_size (x : ℚ) : rational (-x) = rational x := by
  simp [rational_eq]

lemma unary {x : Cell} {s : ℕ} (h : Safe x s) (v : ℚ) (work : ℕ)
    (hv : rational v ≤ s + 2)
    (hw : work ≤ (rational x.val + 2)^2 + 2*(rational x.val+2)) :
    Safe ⟨v,x.work+work⟩ (s+2) := by
  refine ⟨hv, (Nat.add_le_add h.2 hw).trans ?_⟩
  apply le_trans _ (cap_extra (a:=s) (b:=rational x.val) (t:=s+2) (by omega)
    (by have := h.1; omega))
  apply Nat.add_le_add_left
  unfold QueryBits.bound
  nlinarith [Nat.zero_le ((rational x.val)^3),Nat.zero_le ((rational x.val)^4)]

lemma Safe.neg {x : Cell} {s : ℕ} (h : Safe x s) : Safe x.neg (s+2) :=
  unary h _ _ (by rw [neg_size]; exact h.1.trans (by omega)) (by omega)

lemma Safe.recip {x : Cell} {s : ℕ} (h : Safe x s) : Safe x.recip (s+2) := by
  apply unary h _ _ _ (by omega)
  have hh := h.1
  rw [rational_eq] at hh ⊢
  rw [Rat.num_inv,Rat.den_inv,Int.natAbs_mul,Int.natAbs_sign,Int.natAbs_natCast]
  split <;> simp [Nat.size_one]; omega

lemma Safe.fl {x : Cell} {s : ℕ} (h : Safe x s) : Safe x.fl (s+2) := by
  apply unary h _ _ _ le_rfl
  have hh := h.1
  have ht := Nat.size_le_size (Int.natAbs_ediv_le_natAbs x.val.num x.val.den)
  rw [rational_eq] at hh ⊢
  rw [Rat.num_intCast,Rat.den_intCast,Nat.size_one]
  omega

@[simp] lemma fl_val (x : Cell) : x.fl.val = ⌊x.val⌋ := by
  simp [fl,Rat.floor_def']

def dot (x y : Fin n → Cell) : Cell :=
  let r := QueryBits.dot (fun i => (x i).val) (fun i => (y i).val)
  ⟨r.1, ((∑ i, (x i).work) + (∑ i, (y i).work)) + r.2⟩

@[simp] lemma dot_val (x y : Fin n → Cell) :
    (dot x y).val = (fun i => (x i).val) ⬝ᵥ (fun i => (y i).val) := QueryBits.dot_eq _ _

lemma work_sum {x : Fin n → Cell} {s : ℕ} (h : ∀ i, Safe (x i) s) :
    ∑ i, (x i).work ≤ cap (n*s) := by
  calc
    _ ≤ ∑ _ : Fin n, cap s := Finset.sum_le_sum (fun i _ => (h i).2)
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      cases n with
      | zero => simp [cap]
      | succ n =>
        unfold cap
        rw [← Nat.mul_assoc]
        apply Nat.mul_le_mul_left
        apply QueryBits.bound_mono
        rw [Nat.succ_mul]; omega

lemma dot_safe {x y : Fin n → Cell} {s t : ℕ}
    (hx : ∀ i, Safe (x i) s) (hy : ∀ i, Safe (y i) t) :
    Safe (dot x y) (2*(n*s+n*t)+3) := by
  let a := fun i => (x i).val
  let b := fun i => (y i).val
  have hs : rationalVector a + rationalVector b ≤ n*s+n*t :=
    Nat.add_le_add (vec_le fun i => (hx i).1) (vec_le fun i => (hy i).1)
  exact ⟨(QueryBits.dot_size_le a b).trans (by omega),
    (Nat.add_le_add ((Nat.add_le_add (work_sum hx) (work_sum hy)).trans (cap_add _ _))
      (QueryBits.dot_cost_le a b)).trans (cap_extra (by omega) (by omega))⟩

def mul (x y : Cell) := dot ![x] ![y]
def add (x y : Cell) := dot ![x,y] ![natural 1,natural 1]
def sub (x y : Cell) := add x y.neg
def div (x y : Cell) := mul x y.recip
def trunc (D : ℕ) (x : Cell) := div (mul x (natural D)).fl (natural D)

@[simp] lemma mul_val (x y : Cell) : (mul x y).val = x.val * y.val := by
  simp [mul,dotProduct]
@[simp] lemma add_val (x y : Cell) : (add x y).val = x.val + y.val := by
  simp [add,dotProduct,Fin.sum_univ_succ,natural,read]
@[simp] lemma sub_val (x y : Cell) : (sub x y).val = x.val - y.val := by
  simp [sub,neg,sub_eq_add_neg]
@[simp] lemma div_val (x y : Cell) : (div x y).val = x.val / y.val := by
  simp [div,recip,div_eq_mul_inv]
@[simp] lemma trunc_val (D : ℕ) (x : Cell) : (trunc D x).val = quant D x.val := by
  simp [trunc,quant,natural,read]

variable {x y : Cell} {s t : ℕ}

lemma Safe.mul (hx : Safe x s) (hy : Safe y t) : Safe (mul x y) (2*(s+t)+3) := by
  simpa only [Nat.one_mul] using dot_safe (x:=![x]) (y:=![y]) (s:=s) (t:=t)
    (by intro i; fin_cases i; exact hx) (by intro i; fin_cases i; exact hy)

lemma Safe.add (hx : Safe x s) (hy : Safe y t) : Safe (add x y) (4*(s+t)+15) := by
  have h := dot_safe (x:=![x,y]) (y:=![natural 1,natural 1]) (s:=s+t) (t:=3)
    (by intro i; fin_cases i; exact hx.weaken (by omega); exact hy.weaken (by omega))
    (by intro i; fin_cases i <;> exact nat_safe (by decide))
  exact h.weaken (by omega)

lemma Safe.sub (hx : Safe x s) (hy : Safe y t) : Safe (sub x y) (4*(s+t+2)+15) := by
  exact (hx.add hy.neg).weaken (by omega)

lemma Safe.div (hx : Safe x s) (hy : Safe y t) : Safe (div x y) (2*(s+t+2)+3) := by
  exact (hx.mul hy.recip).weaken (by omega)

lemma Safe.trunc (hx : Safe x s) {D : ℕ} (hd : D.size+2 ≤ t) :
    Safe (trunc D x) (4*s+6*t+17) := by
  exact (((hx.mul (nat_safe hd)).fl).div (nat_safe hd)).weaken (by omega)

end Cell
end EllipsoidCut.Grid

namespace EllipsoidCut.Grid.Cell
open EncodingSize

/-- Process the k remaining bit positions from the most significant one.
Each trial sets one bit, squares the trial value, compares, then keeps or
clears that bit. Width includes the square and a carry. -/
def trial (m : ℕ) : ℕ → ℕ → ℕ
  | 0, l => l
  | k+1, l =>
    let u := l+2^k
    trial m k (if u^2 ≤ m then u else l)

lemma trial_eq (m k l : ℕ) (lo : l^2 ≤ m) (hi : m < (l+2^k)^2) :
    trial m k l = m.sqrt := by
  induction k generalizing l with
  | zero => exact Nat.eq_sqrt'.mpr ⟨lo,by simpa using hi⟩
  | succ k ih =>
    rw [trial]
    split
    · rename_i h
      apply ih _ h
      rwa [show l+2^k+2^k = l+2^(k+1) by ring]
    · exact ih _ lo (by omega)

def isqrt (m : ℕ) := trial m m.size 0

lemma isqrt_eq (m : ℕ) : isqrt m = m.sqrt := by
  apply trial_eq _ _ _ (by simp)
  rw [zero_add]
  have h := Nat.lt_size_self m
  nlinarith

def rootCost (m : ℕ) :=
  let w := 2*m.size+2
  m.size*(w^2+4*w) + w

/-- The test for an exact root compares the two cross products after
squaring the candidate numerator and denominator. Four multiplications,
two sign scans and a comparison. On the fallback branch three products
build the radicand and one increment rounds the trial result upwards. -/
def root (p : ℕ) (x : Cell) : Cell :=
  let a := x.val.num.natAbs
  let b := x.val.den
  let w := 4*(rational x.val+p.size+2)
  let r := div (natural (isqrt a)) (natural (isqrt b))
  let tests := x.work + (rootCost a + rootCost b + (4*w^2+3*w) + r.work)
  if 0 < r.val ∧ r.val^2 = x.val then ⟨r.val,tests⟩ else
    let m := a * b * p^2
    let z := div (natural (isqrt m + 1)) (mul (natural b) (natural p))
    ⟨z.val,tests + (3*w^2+w+rootCost m+z.work)⟩

@[simp] lemma root_val (p : ℕ) (x : Cell) :
    (root p x).val = normalization p x.val := by
  simp only [root,normalization,div_val,mul_val,natural,read,isqrt_eq,rootUp]
  split <;> rfl

lemma size_prod (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  rw [Nat.size_le,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

lemma sqrt_inc_size (m : ℕ) : (isqrt m+1).size ≤ m.size+1 := by
  rw [Nat.size_le,pow_succ,isqrt_eq]
  have h := Nat.lt_size_self m
  have h' := Nat.sqrt_le_self m
  omega

lemma sqrt_charge {m u : ℕ} (h : m.size ≤ u) : rootCost m ≤ QueryBits.bound u := by
  apply le_trans _ (QueryBits.bound_mono h)
  unfold rootCost QueryBits.bound
  nlinarith [Nat.zero_le (m.size^3),Nat.zero_le (m.size^4)]

lemma test_charge (s : ℕ) :
    4*(4*(s+2))^2+3*(4*(s+2)) ≤ QueryBits.bound s := by
  unfold QueryBits.bound
  nlinarith [Nat.zero_le (s^3),Nat.zero_le (s^4)]

lemma bound_cap (s : ℕ) : QueryBits.bound s ≤ cap (s+1) :=
  (Nat.le_add_left _ (cap s)).trans (cap_extra le_rfl (by omega))

lemma Safe.root {x : Cell} {p s t : ℕ} (hx : Safe x s) (hp : p.size+2 ≤ t) :
    Safe (root p x) (100*(s+t+1)) := by
  let a := x.val.num.natAbs
  let b := x.val.den
  let m := a*b*p^2
  let r := Cell.div (natural (isqrt a)) (natural (isqrt b))
  let z := Cell.div (natural (isqrt m + 1)) (Cell.mul (natural b) (natural p))
  let w := 4*(rational x.val+p.size+2)
  let U := 2*(s+t)+2
  have hs : a.size + b.size + 1 ≤ s := by simpa [a,b,rational_eq] using hx.1
  have hm : m.size ≤ U := by
    unfold m U
    rw [pow_two]
    have := size_prod (a*b) (p*p)
    have := size_prod a b
    have := size_prod p p
    omega
  have hr : Safe r (4*s+15) :=
    ((nat_safe (m:=isqrt a) (s:=s+2) (by
      rw [isqrt_eq]; have := Nat.size_le_size (Nat.sqrt_le_self a); omega)).div
      (nat_safe (m:=isqrt b) (s:=s+2) (by
      rw [isqrt_eq]; have := Nat.size_le_size (Nat.sqrt_le_self b); omega))).weaken (by omega)
  have hz : Safe z (2*(U+3+(2*(s+2+t)+3)+2)+3) :=
    (nat_safe (m:=isqrt m+1) (s:=U+3) (by have := sqrt_inc_size m; omega)).div
      ((nat_safe (m:=b) (s:=s+2) (by omega)).mul (nat_safe hp))
  have htc : 4*w^2+3*w ≤ cap (U+1) :=
    ((test_charge _).trans (QueryBits.bound_mono (by unfold U; have := hx.1; omega))).trans
      (bound_cap U)
  have ha := (sqrt_charge (m:=a) (u:=U) (by unfold U; omega)).trans (bound_cap U)
  have hb := (sqrt_charge (m:=b) (u:=U) (by unfold U; omega)).trans (bound_cap U)
  have hc := (sqrt_charge hm).trans (bound_cap U)
  have hd : 3*w^2+w ≤ cap (U+1) := by omega
  have hab := (Nat.add_le_add ha hb).trans (cap_add _ _)
  have ht := (Nat.add_le_add hab htc).trans (cap_add _ _)
  have ht' := (Nat.add_le_add ht hr.2).trans (cap_add _ _)
  have htests := (Nat.add_le_add hx.2 ht').trans (cap_add _ _)
  have hlast := (Nat.add_le_add ((Nat.add_le_add hd hc).trans (cap_add _ _)) hz.2).trans
    (cap_add _ _)
  unfold Cell.root
  dsimp only
  split
  · exact ⟨hr.1.trans (by omega),htests.trans (cap_mono (by unfold U; omega))⟩
  · exact ⟨hz.1.trans (by unfold U; omega),
      ((Nat.add_le_add htests hlast).trans (cap_add _ _)).trans (cap_mono (by unfold U; omega))⟩

end EllipsoidCut.Grid.Cell
