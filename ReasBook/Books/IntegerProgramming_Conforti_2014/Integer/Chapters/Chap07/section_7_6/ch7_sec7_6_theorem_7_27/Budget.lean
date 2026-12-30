/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_6.ch7_sec7_6_theorem_7_27.NormalizeCost

/-! Construct a single polynomial in total input length from the explicit
operation bounds. The value projection checks the cost expressions by
definitional equality. Oracle reply length enters by composition. -/
namespace Weak727.Bits
open EllipsoidCut EncodingSize

namespace Budget
noncomputable section

structure Sizes where
  n : ℕ
  radius : ℕ
  vector : ℕ
  tolerance : ℕ

def Sizes.total (s : Sizes) := s.n + s.radius + (s.vector + s.tolerance)

structure Form where
  value : Sizes → ℕ
  poly : Polynomial ℕ
  bound : ∀ s, value s ≤ poly.eval s.total

instance : Add Form := ⟨fun a b => ⟨fun s => a.value s + b.value s, a.poly + b.poly, by
  intro s
  rw [Polynomial.eval_add]
  exact Nat.add_le_add (a.bound s) (b.bound s)⟩⟩

instance : Mul Form := ⟨fun a b => ⟨fun s => a.value s * b.value s, a.poly * b.poly, by
  intro s
  rw [Polynomial.eval_mul]
  exact Nat.mul_le_mul (a.bound s) (b.bound s)⟩⟩

instance : Pow Form ℕ := ⟨fun a k => ⟨fun s => a.value s ^ k, a.poly ^ k, by
  intro s
  rw [Polynomial.eval_pow]
  exact Nat.pow_le_pow_left (a.bound s) k⟩⟩

instance (k : ℕ) : OfNat Form k := ⟨⟨fun _ => k,Polynomial.C k,by simp⟩⟩

def reply (p : Polynomial ℕ) (a : Form) : Form :=
  ⟨fun s => p.eval (a.value s),p.comp a.poly,by
    intro s
    rw [Polynomial.eval_comp]
    exact Grid.poly_mono p (a.bound s)⟩

def n : Form := ⟨Sizes.n,Polynomial.X,by intro s; rw [Polynomial.eval_X,Sizes.total]; omega⟩
def R : Form := ⟨Sizes.radius,Polynomial.X,by intro s; rw [Polynomial.eval_X,Sizes.total]; omega⟩
def V : Form := ⟨Sizes.vector,Polynomial.X,by intro s; rw [Polynomial.eval_X,Sizes.total]; omega⟩
def D : Form := ⟨Sizes.tolerance,Polynomial.X,by intro s; rw [Polynomial.eval_X,Sizes.total]; omega⟩

def bound (s : Form) := 100 * (s+3)^4
def cap (s : Form) := s * bound s
def precision (m : Form) := 4*m*(m+1)
def denominator (m t : Form) := 4*m*precision m + 2*t + 1
def width (m B t : Form) := (2*B + 4*t) + 2*denominator m t + 1
def image (m s : Form) := 2*(m*s+m*s)+3
def quad (m s : Form) := 2*(m*s+m*image m s)+3

def update (m B T A : Form) :=
  let s := width m B T + A + m + 4*precision m + denominator m (T+1) + 5
  let w := 100000*(s+image m s+quad m s+1)
  2*s^2+6*s + (m+1)*(m*(cap w+w))

def run (m B T C U : Form) :=
  let Q := m * width m B T
  let cmp := 2*bound (C+Q) + bound (2*(2*(C+Q)+3)) + 1 + Q
  let round := 4*(T+1)+Q+U+2*C+Q+U+update m B T (C+U)+cmp
  let initial := m*(2+m*(2*B+4)) + 2*B+1
  initial + (1+T*round)

def tol (d : Form) := 2*(d+8+2)+3
def test (Q A d : Form) := bound (Q+A) + bound (d + (2*(Q+A)+3))
def scale (Q : Form) := 2*(Q+(Q+2)+2)+3

def normalize (Q : Form) :=
  let w := Q+2
  let scan := 2 + n*(w + bound (w+w) + w)
  scan + bound (2+w) + n*(cap (scale Q) + scale Q)

def norm := 2*(V+V)+3
def Tp := 4*(n+1)*(n+2)*(R+1+(D+norm+2))+1
def Td := 4*(n+1)*((n+1)+1)*(0+(D+R+norm+4))+1
def Qp := (n+1)*width (n+1) (R+1) Tp
def Qd := (n+1)*width (n+1) 0 Td

def primal (p : Polynomial ℕ) :=
  let C := 2 + V
  let H := reply p (n+R+(Qp+tol D))
  let U := cap (tol D) + (Qp+tol D) + 1 + H + (2+H) + 2
  C + run (n+1) (R+1) Tp C U + (1+Qp)

def dual (p : Polynomial ℕ) :=
  let C := (n+1)*2
  let H := reply p (n+R+(Qd+tol D))
  let diff := 4*(H+V+2)+15
  let A := n*diff
  let U := test Qd Qd 3 + cap (tol D) + (Qd+tol D) + 1 + H +
    n*(cap diff + diff) + cap (tol (D+2)) + test Qd A (tol (D+2)) +
    A + (3+n*2+2+A+Qd) + 2
  C + run (n+1) 0 Td C U + 1 + normalize Qd

end
end Budget

variable {n : ℕ}

theorem primal_polynomial (p : Polynomial ℕ) (R : ℚ) (q : WeakOptimizationQuery n) :
    primalBudget R q p ≤ (Budget.primal p).poly.eval (n + rational R + q.encodingSize) :=
  (Budget.primal p).bound ⟨n,rational R,rationalVector q.objective,rational q.epsilon⟩

set_option maxRecDepth 8000 in
theorem dual_polynomial (p : Polynomial ℕ) (R : ℚ) (q : WeakSeparationQuery n) :
    dualBudget R q p ≤ (Budget.dual p).poly.eval (n + rational R + q.encodingSize) :=
  (Budget.dual p).bound ⟨n,rational R,rationalVector q.point,rational q.delta⟩

theorem primal_poly_queries (hn : 0 < n) (R : ℚ) (o : SepOracle n) (q : WeakOptimizationQuery n) :
    ∀ z ∈ (primalRun R o q).queries, (subquery q z).encodingSize ≤
      (Budget.Qp + Budget.tol Budget.D).poly.eval (n + rational R + q.encodingSize) :=
  fun z hz => (primal_queries hn R o q z hz).trans
    ((Budget.Qp + Budget.tol Budget.D).bound ⟨n,rational R,rationalVector q.objective,rational q.epsilon⟩)

theorem dual_poly_queries (hn : 0 < n) (R : ℚ) (o : OptOracle n) (q : WeakSeparationQuery n) :
    ∀ z ∈ (dualRun R o q).queries, (objQuery q (Matrix.vecTail z)).encodingSize ≤
      (Budget.Qd + Budget.tol Budget.D).poly.eval (n + rational R + q.encodingSize) :=
  fun z hz => (dual_queries hn R o q z hz).trans
    ((Budget.Qd + Budget.tol Budget.D).bound ⟨n,rational R,rationalVector q.point,rational q.delta⟩)

end Weak727.Bits
