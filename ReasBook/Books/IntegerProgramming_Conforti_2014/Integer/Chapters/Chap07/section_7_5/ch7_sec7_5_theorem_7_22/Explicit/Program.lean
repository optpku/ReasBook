/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Explicit.Tables

/-! Explicit-system feasibility. All charges use bit lengths of the
materialized data. Multiplication is padded schoolbook multiplication.
A table transfer includes sequential bit access, counter/address updates
and a full scan in case indexed access is unavailable. -/
namespace Explicit722
open EncodingSize EllipsoidCut EllipsoidCut.Grid
variable {m n : ℕ}

structure Config where
  a : ℕ
  e : ℕ
  K : ℕ
  d : ℕ

/-- Binary register product including both reads, partial products, carry
passes, and the write. The loop index fits in the additional counter. -/
def product (x y : ℕ) := 8*(x.size+y.size+2)^2

def power (x : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | k+1 =>
    let p := power x k
    (p.1*x, p.2 + product p.1 x + 2*(k.size+1))

lemma power_eq (x k : ℕ) : (power x k).1 = x^k := by
  induction k with
  | zero => simp [power]
  | succ k ih => simp [power,ih,pow_succ]

lemma power_work {x : ℕ} (hx : 1 ≤ x) (k : ℕ) :
    (power x k).2 ≤ 1+k*(product (x^k) x + 2*(k.size+1)) := by
  induction k with
  | zero => simp [power]
  | succ k ih =>
    rw [power,Nat.succ_mul k]
    simp only [power_eq]
    have hm : product (x^k) x + 2*(k.size+1) ≤ product (x^(k+1)) x + 2*((k+1).size+1) := by
      unfold product
      have hp := Nat.size_le_size (Nat.pow_le_pow_right hx (Nat.le_succ k))
      have hk := Nat.size_le_size (Nat.le_succ k)
      gcongr
    have := Nat.mul_le_mul_left k hm
    omega

/-- Compute H = (a+1)(n+L+1)^e+1 and its work. The four additions use
registers padded to the combined input and output widths. -/
def scale (a e s : ℕ) : ℕ × ℕ :=
  let p := power (s+1) e
  let H := (a+1)*p.1+1
  (H,p.2 + product (a+1) p.1 + 16*(s.size+a.size+H.size+4))

lemma scale_eq (a e s : ℕ) : (scale a e s).1 = major a e s+1 := by
  simp [scale,major,power_eq]

/-- Scan W bit positions with a padded W+1 bit address. One transfer
allows for a search, comparison, read, write, and counter updates. -/
def transfer (W : ℕ) := 8*(W+1)^2

/-- At each field, pay for a source read, row/column and sign tests,
destination write, prefix and digit formation and traversal. The second
term charges traversal of the encoded bits with read and write scans. -/
def build (cells src dst : ℕ) :=
  (8*cells + 2*(src+dst) + 2)*transfer (src+dst)

/-- Read the header and count fields and bits. Include the product m(n+1),
two subtractions, halving and the dimension addition. -/
def unpack (m n bits : ℕ) :=
  build (m*(n+1)) bits bits + product m (n+1) + 8*transfer (bits+n+m)

/-- Shift the single leading one, append denominator and sign, and store
the common RHS. Counter increments are charged for every emitted bit. -/
def shift (H : ℕ) := (H+3)*(4*(H.size+2))

/-- The call has one shared table. The solver's own bill includes its
arithmetic and plan evaluation. Account separately for its incoming frame,
dispatch, and lookups. For n ≤ 1 the endpoint branch may rebuild a plan
at every attempt, so allow all m+1 builds in that branch. -/
def invoke (m n bits work : ℕ) :=
  let copies := if 1 < n then 1 else m+1
  let plans := copies * (4*m+1)
  work + (bits + plans + work + 2)*transfer bits

def emit (n bits : ℕ) := (n + 3*bits + 1)*transfer (bits+n)

structure Charges where
  input : ℕ
  exponent : ℕ
  dyadic : ℕ
  rows : ℕ
  call : ℕ
  output : ℕ
  deriving Repr

def Charges.total (w : Charges) :=
  w.input + w.exponent + w.dyadic + w.rows + w.call + w.output

structure Reply (n : ℕ) where
  result : Option (Vector ℚ n)
  message : List Bool
  charges : Charges
  deriving Repr

def Reply.answer (r : Reply n) : Answer n := (view r.result,r.charges.total)

/-- The same stored extension supplies both the costed call and its
serialization. The rational answer is frozen before the outbound pass. -/
def execute (c : Config) (u : Rows m n) : Reply n :=
  let raw := u.encode.length
  let L := Rows.count m n raw
  let h := scale c.a c.e (n+L)
  let t := u.extend h.1
  let bits := t.encode.length
  let r := decideSystem c.K c.d t.A t.b
  let out := freeze r.1
  let wire := packet out
  ⟨out,wire,⟨unpack m n raw, h.2, shift h.1,
    build ((n+n+m)*(n+1)) (raw + (h.1+3)) bits,
    invoke (n+n+m) n bits r.2, emit n wire.length⟩⟩

/-- The matrix signature denotes its explicit table of coefficients. -/
def solve (c : Config) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : Answer n :=
  (execute c (Rows.pack A b)).answer

lemma execute_answer (c : Config) (u : Rows m n) :
    (execute c u).answer.1 =
      let t := u.extend (major c.a c.e (n+length u.A u.b)+1)
      (decideSystem c.K c.d t.A t.b).1 := by
  simp only [execute,Reply.answer,view_freeze,Rows.count_encode,scale_eq]

lemma execute_packet (c : Config) (u : Rows m n) :
    (execute c u).message = packet (execute c u).result ∧
    (execute c u).message.length ≤ (execute c u).answer.2 := by
  refine ⟨rfl,?_⟩
  have h (w : ℕ) : w ≤ emit n w := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by unfold transfer; positivity))
    omega
  exact (h _).trans (Nat.le_add_left _ _)

end Explicit722
