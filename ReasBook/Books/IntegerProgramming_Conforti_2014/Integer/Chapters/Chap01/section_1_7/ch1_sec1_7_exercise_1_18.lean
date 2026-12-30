/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_1_proposition_1_18

/-! Proposition 1.7 and Exercise 1.18. Binary Euclid with optional Bézout
back substitution. Division and multiplication both descend one dividend
or multiplier bit at a time. The cost model counts bit cells in padded
scans: a shift, comparison, signed addition/subtraction, or copy scans
its register width. The binary representations include carry/sign room.
No unit-cost division or multiplication of arbitrary inputs is used. -/
namespace BinaryEuclid

structure QR where
  q : ℕ
  r : ℕ
  cost : ℕ
  deriving Repr

/-- Each bit round reserves scans for reading the bit and shifting the
dividend, doubling and extending the remainder, comparing, subtracting,
shifting and extending the quotient, and copying the result. -/
def divide (a b : ℕ) : QR :=
  if ha : a = 0 then ⟨0, 0, b.size + 2⟩ else
    let p := divide (a/2) b
    let t := 2*p.r + a%2
    let cost := p.cost + 8*(a.size + b.size + 2)
    if b ≤ t then ⟨2*p.q+1, t-b, cost⟩ else ⟨2*p.q, t, cost⟩
termination_by a
decreasing_by omega

private lemma half_bits {a t : ℕ} (ht : 2*t < a) : t.size + 1 ≤ a.size := by
  have hl := Nat.lt_size_self a
  cases hs : a.size with
  | zero => rw [hs, pow_zero] at hl; omega
  | succ k =>
    rw [hs, pow_succ] at hl
    exact Nat.succ_le_succ (Nat.size_le.mpr (by omega))

private lemma shift_bits {a : ℕ} (ha : a ≠ 0) : (a/2).size + 1 ≤ a.size := by
  have hl := Nat.lt_size_self a
  cases hs : a.size with
  | zero => rw [hs, pow_zero] at hl; omega
  | succ k =>
    rw [hs, pow_succ] at hl
    exact Nat.succ_le_succ (Nat.size_le.mpr (by omega))

theorem divide_spec (a b : ℕ) (hb : 0 < b) :
    a = b*(divide a b).q + (divide a b).r ∧ (divide a b).r < b ∧
    (divide a b).cost ≤ (a.size+1) * (8*(a.size+b.size+2)) := by
  rw [divide]
  split
  · subst a
    refine ⟨by simp, hb, ?_⟩
    simp
  next ha =>
    obtain ⟨eq, hr, hcost⟩ := divide_spec (a/2) b hb
    have hsize := shift_bits ha
    have bound : (divide (a/2) b).cost ≤ a.size*(8*(a.size+b.size+2)) :=
      hcost.trans (Nat.mul_le_mul hsize (by omega))
    dsimp only
    split <;> dsimp only
    · refine ⟨?_, by omega, by rw [add_mul, one_mul]; omega⟩
      rw [mul_add, mul_one, mul_left_comm b 2]
      omega
    · refine ⟨?_, by omega, by rw [add_mul, one_mul]; omega⟩
      rw [mul_left_comm b 2]
      omega
termination_by a
decreasing_by omega

/-- Signed shift-and-add. The multiplier's low bit determines the addend.
The running product fits in the sum of the operand widths plus sign and
carry. Each round scans for the low bit, drops it, doubles the previous
product, adds the optional signed multiplicand and copies the result. -/
def times (q : ℕ) (y : ℤ) : ℤ × ℕ :=
  if hq : q = 0 then (0, y.natAbs.size+2) else
    let p := times (q/2) y
    (2*p.1 + if q%2 = 0 then 0 else y, p.2 + 5*(q.size + y.natAbs.size + 2))
termination_by q
decreasing_by omega

theorem times_spec (q : ℕ) (y : ℤ) :
    (times q y).1 = q*y ∧ (times q y).2 ≤ (q.size+1)*(5*(q.size+y.natAbs.size+2)) := by
  rw [times]
  split
  · subst q
    simp
  next hq =>
    obtain ⟨eq,hcost⟩ := times_spec (q/2) y
    have hs := shift_bits hq
    have bound : (times (q/2) y).2 ≤ q.size*(5*(q.size+y.natAbs.size+2)) :=
      hcost.trans (Nat.mul_le_mul hs (by omega))
    refine ⟨?_, by dsimp only; rw [add_mul, one_mul]; omega⟩
    dsimp only
    rw [eq]
    split
    · have h : (q:ℤ) = 2 * ((q/2 : ℕ):ℤ) := by omega
      rw [h]; ring
    · have h : (q:ℤ) = 2 * ((q/2 : ℕ):ℤ) + 1 := by omega
      rw [h]; ring
termination_by q
decreasing_by omega

structure Answer where
  g : ℕ
  x : ℤ
  y : ℤ
  cost : ℕ
  deriving Repr

/-- The two modes share the forward division chain. The extended mode
computes the coefficients during unwinding. The per-call scans include
the zero test, saving the operands, and copying the returned gcd. -/
def run (extended : Bool) (a b : ℕ) : Answer :=
  if hb : b = 0 then ⟨a,1,0,4*(a.size+2)⟩ else
    let p := divide a b
    let z := run extended b p.r
    let cost := z.cost + p.cost + 4*(a.size+b.size+2)
    if extended then
      let prod := times p.q z.y
      let w := z.x.natAbs.size + p.q.size + z.y.natAbs.size + 3
      ⟨z.g, z.y, z.x - prod.1, cost + prod.2 + 3*w⟩
    else ⟨z.g,0,0,cost⟩
termination_by b
decreasing_by exact (divide_spec a b (Nat.pos_of_ne_zero hb)).2.1

/-- Width of the largest coefficient register needed after unwinding one
step. The product is bounded using a = bq + r and the tail estimates. -/
private lemma coefficients (a b q r : ℕ) (hb : 0 < b) (ha : b ≤ a) (eq : a = b*q + r)
    (x y : ℤ) (h : (r = 0 ∧ x = 1 ∧ y = 0) ∨ (x.natAbs ≤ r ∧ y.natAbs ≤ b)) :
    y.natAbs ≤ b ∧ (x - q*y).natAbs ≤ a := by
  rcases h with ⟨_, rfl, rfl⟩|⟨hx,hy⟩
  · simp
    omega
  · refine ⟨hy, (Int.natAbs_sub_le _ _).trans ?_⟩
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have := Nat.mul_le_mul_left q hy
    rw [mul_comm q b] at this
    omega


def budget (s : ℕ) := (s+1)*(100*(s+3)^2)

private lemma cumulative (s t x y q a cost divCost prodCost : ℕ)
    (ht : t+1 ≤ s) (hx : x ≤ s) (hy : y ≤ s) (hq : q ≤ s) (ha : a ≤ s)
    (hcost : cost ≤ budget t)
    (hd : divCost ≤ (a+1)*(8*(s+2)))
    (hp : prodCost ≤ (q+1)*(5*(q+y+2))) :
    cost + divCost + 4*(s+2) + prodCost + 3*(x+q+y+3) ≤ budget s := by
  have hc : cost ≤ s*(100*(s+3)^2) := hcost.trans (Nat.mul_le_mul ht
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  have hd' := hd.trans (Nat.mul_le_mul_right _ (show a+1 ≤ s+1 by omega))
  have hp' := hp.trans (Nat.mul_le_mul (show q+1 ≤ s+1 by omega)
    (show 5*(q+y+2) ≤ 5*(2*s+2) by omega))
  unfold budget
  nlinarith [Nat.zero_le (s^2)]

/-- Both modes return the gcd, and the extended mode also returns signed
coefficients in the same run. The invariant bounds their absolute values
and the total cost for the actual input. -/
theorem run_spec (extended : Bool) (a b : ℕ) (_ha : 0 < a) (hab : b ≤ a) :
    let z := run extended a b
    z.g = a.gcd b ∧
    (extended = true → (a:ℤ)*z.x + b*z.y = z.g) ∧
    ((b = 0 ∧ z.x = 1 ∧ z.y = 0) ∨ (z.x.natAbs ≤ b ∧ z.y.natAbs ≤ a)) ∧
    z.cost ≤ budget (a.size+b.size) := by
  rw [run]
  split
  · subst b
    simp [budget]
    nlinarith [Nat.zero_le (a.size^2), Nat.zero_le (a.size^3)]
  next hne =>
    have hb := Nat.pos_of_ne_zero hne
    let p := divide a b
    let z := run extended b p.r
    obtain ⟨eq,hr,hd⟩ := divide_spec a b hb
    change a = b*p.q + p.r at eq
    change p.r < b at hr
    have g : a.gcd b = b.gcd p.r := by
      have hr' : a%b = p.r := by
        calc
          a%b = (p.r + b*p.q)%b := by rw [add_comm p.r, ← eq]
          _ = p.r := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      rw [Nat.gcd_comm, Nat.gcd_rec, hr', Nat.gcd_comm]
    obtain ⟨hg,he,hxy,hcost⟩ := run_spec extended b p.r hb hr.le
    have hq : 0 < p.q := by
      by_contra! h
      have hz : p.q = 0 := by omega
      rw [hz, mul_zero] at eq
      omega
    have hqb : b ≤ b*p.q := by simpa using Nat.mul_le_mul_left b hq
    have hqa : p.q ≤ a := by
      have := Nat.mul_le_mul_right p.q (show 1 ≤ b from hb)
      rw [one_mul] at this
      omega
    have hs : b.size+p.r.size+1 ≤ a.size+b.size := by
      have := half_bits (show 2*p.r < a by omega)
      omega
    have hx : z.x.natAbs.size ≤ a.size+b.size := by
      have hle : z.x.natAbs ≤ b := by
        rcases hxy with ⟨_, hx, _⟩|⟨hx,_⟩
        · change z.x = 1 at hx
          rw [hx]; exact hb
        · exact hx.trans hr.le
      exact (Nat.size_le_size hle).trans (by omega)
    have hy : z.y.natAbs.size ≤ a.size+b.size := by
      have hle : z.y.natAbs ≤ b := by
        rcases hxy with ⟨_, _, hy⟩|⟨_,hy⟩
        · change z.y = 0 at hy
          rw [hy]; exact Nat.zero_le _
        · exact hy
      exact (Nat.size_le_size hle).trans (by omega)
    have bound := cumulative (a.size+b.size) (b.size+p.r.size)
      z.x.natAbs.size z.y.natAbs.size p.q.size a.size z.cost p.cost (times p.q z.y).2
      hs hx hy ((Nat.size_le_size hqa).trans (by omega)) (by omega)
      hcost hd (times_spec p.q z.y).2
    dsimp only
    split
    next h =>
      refine ⟨hg.trans g.symm, ?_, ?_, bound⟩
      · intro _
        change (a:ℤ)*z.y + b*(z.x - (times p.q z.y).1) = z.g
        rw [(times_spec p.q z.y).1]
        have e : (a:ℤ) = (b:ℤ)*p.q + p.r := by exact_mod_cast eq
        rw [e]
        have he' := he h
        change (b:ℤ)*z.x + p.r*z.y = z.g at he'
          -- this relation is the recursive certificate
        linear_combination he'
      · right
        change z.y.natAbs ≤ b ∧ (z.x - (times p.q z.y).1).natAbs ≤ a
        rw [(times_spec p.q z.y).1]
        exact coefficients a b p.q p.r hb hab eq z.x z.y hxy
    next h =>
      refine ⟨hg.trans g.symm, fun e => (h e).elim, Or.inr ⟨Nat.zero_le _, Nat.zero_le _⟩, ?_⟩
      exact le_trans (Nat.le.intro (by rw [← add_assoc] : z.cost + p.cost + 4*(a.size+b.size+2)
        + ((times p.q z.y).2 + 3*(z.x.natAbs.size+p.q.size+z.y.natAbs.size+3)) = _)) bound
termination_by b
decreasing_by exact hr

theorem proposition_1_7 (a b : ℕ) (ha : 0 < a) (hab : b ≤ a) :
    (run false a b).g = a.gcd b ∧ (run false a b).cost ≤ budget (a.size+b.size) :=
  ⟨(run_spec false a b ha hab).1, (run_spec false a b ha hab).2.2.2⟩

theorem exercise_1_18 (a b : ℕ) (ha : 0 < a) (hab : b ≤ a) :
    let z := run true a b
    z.g = a.gcd b ∧ (a:ℤ)*z.x + b*z.y = z.g ∧ z.cost ≤ budget (a.size+b.size) :=
  ⟨(run_spec true a b ha hab).1, (run_spec true a b ha hab).2.1 rfl,
    (run_spec true a b ha hab).2.2.2⟩

theorem polynomial (extended : Bool) :
    Function.PolynomiallyBoundedByNat (fun i : EuclideanInput => (run extended i.a i.b).cost)
      EuclideanInput.encodingSize := by
  refine ⟨(Polynomial.X+1) * (Polynomial.C 100 * (Polynomial.X+Polynomial.C 3)^2), ?_⟩
  intro i
  simpa [budget, EuclideanInput.encodingSize] using (run_spec extended i.a i.b i.a_pos i.b_le_a).2.2.2

end BinaryEuclid
