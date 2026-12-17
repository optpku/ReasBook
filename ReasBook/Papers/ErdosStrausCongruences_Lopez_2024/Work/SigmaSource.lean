/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.ESExperiment.Base
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-!
External-definition integration from Elsholtz--Tao, arXiv:1107.1010v6,
Section 2, equations (2.13)--(2.22).
The target paper gives only the projection. The nine domain equations below
are taken from its cited primary source, rather than invented locally.
The primary source describes its sextuples as nonzero before (2.13).
Here the coordinatewise nonzero convention is explicit. It is kept separate
from the projection lemma, which requires only the central equation.
Section 2 starts with a nonzero complex n; the source-facing declaration
retains that hypothesis. The polynomial lemma below is valid even at n=0.
No external existence or uniqueness theorem is postulated here.
-/

namespace ESExperiment.SigmaSource

structure Coordinates where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  e : ℂ
  f : ℂ

structure SigmaII (n : ℂ) (v : Coordinates) : Prop where
  a_ne : v.a ≠ 0
  b_ne : v.b ≠ 0
  c_ne : v.c ≠ 0
  d_ne : v.d ≠ 0
  e_ne : v.e ≠ 0
  f_ne : v.f ≠ 0
  eq13 : 4 * v.a * v.b * v.d = n + v.e
  eq14 : v.c * v.e = v.a + v.b
  eq15 : 4 * v.a * v.b * v.c * v.d = v.a + v.b + n * v.c
  eq16 : 4 * v.a * v.c * v.d * v.e = n + 4 * v.a ^ 2 * v.d + v.e
  eq17 : 4 * v.b * v.c * v.d * v.e = n + 4 * v.b ^ 2 * v.d + v.e
  eq18 : 4 * v.a * v.c * v.d = v.f + 1
  eq19 : v.e * v.f = n + 4 * v.a ^ 2 * v.d
  eq20 : v.b * v.f = n * v.c + v.a
  eq21 : 4 * v.c ^ 2 * v.d * n + 1 = v.f * (4 * v.b * v.c * v.d - 1)

def Surface (n x y z : ℂ) : Prop :=
  4 * x * y * z = n * (y * z + x * z + x * y)

def projection (n : ℂ) (v : Coordinates) : ℂ × ℂ × ℂ :=
  (v.a * v.b * v.d, v.a * v.c * v.d * n, v.b * v.c * v.d * n)

/-- The projection identity needs only the central equation. This broader
algebraic lemma does not redefine the source's nonzero-coordinate domain. -/
theorem projection_mem_surface_of_central_equation {n : ℂ} {v : Coordinates}
    (he : 4 * v.a * v.b * v.c * v.d = v.a + v.b + n * v.c) :
    Surface n (v.a * v.b * v.d) (v.a * v.c * v.d * n)
      (v.b * v.c * v.d * n) := by
  unfold Surface
  calc
    4 * (v.a * v.b * v.d) * (v.a * v.c * v.d * n) * (v.b * v.c * v.d * n) =
        (v.a * v.b * v.c * v.d ^ 2 * n ^ 2) * (4 * v.a * v.b * v.c * v.d) := by ring
    _ = (v.a * v.b * v.c * v.d ^ 2 * n ^ 2) * (v.a + v.b + n * v.c) := by
      rw [he]
    _ = n * ((v.a * v.c * v.d * n) * (v.b * v.c * v.d * n) +
        (v.a * v.b * v.d) * (v.b * v.c * v.d * n) +
        (v.a * v.b * v.d) * (v.a * v.c * v.d * n)) := by ring

/-- The source projection lands on its surface for every source-domain point. -/
theorem projection_mem_surface {n : ℂ} {v : Coordinates} (h : SigmaII n v) :
    Surface n (v.a * v.b * v.d) (v.a * v.c * v.d * n)
      (v.b * v.c * v.d * n) :=
  projection_mem_surface_of_central_equation h.eq15

/-- The codomain of the source's map consists of points on the surface. -/
def SurfacePoint (n : ℂ) :=
  {xyz : ℂ × ℂ × ℂ // Surface n xyz.1 xyz.2.1 xyz.2.2}

/-- An abstract source domain can be used without identifying it with a
particular presentation of all nine equations or a particular nonzero locus.
Only its central equation is required to type the displayed source map. -/
def projectionOnDomain (n : ℂ) (domain : Set Coordinates)
    (hcentral : ∀ v ∈ domain, 4 * v.a * v.b * v.c * v.d = v.a + v.b + n * v.c) :
    domain → SurfacePoint n :=
  fun v => ⟨projection n v.val,
    projection_mem_surface_of_central_equation (hcentral v.val v.property)⟩

theorem projectionOnDomain_value (n : ℂ) (domain : Set Coordinates)
    (hcentral : ∀ v ∈ domain, 4 * v.a * v.b * v.c * v.d = v.a + v.b + n * v.c)
    (v : domain) :
    (projectionOnDomain n domain hcentral v).val =
      (v.val.a*v.val.b*v.val.d, v.val.a*v.val.c*v.val.d*n,
        v.val.b*v.val.c*v.val.d*n) := rfl

/-- Positive integral points obeying the central equation give a solution;
the further coprimality condition gives exactly the Type II interface. -/
theorem positive_integral_typeII {n a b c d : ℕ}
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 4 * a * b * c * d = a + b + n * c)
    (hcop : Nat.gcd n (a * b * d) = 1) :
    TypeII n (a * b * d) (a * c * d * n) (b * c * d * n) := by
  have hs : Solution n (a * b * d) (a * c * d * n) (b * c * d * n) := by
    refine ⟨hn, Nat.mul_pos (Nat.mul_pos ha hb) hd,
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hc) hd) hn,
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb hc) hd) hn, ?_⟩
    calc
      4 * (a * b * d) * (a * c * d * n) * (b * c * d * n) =
          (a * b * c * d ^ 2 * n ^ 2) * (4 * a * b * c * d) := by ring
      _ = (a * b * c * d ^ 2 * n ^ 2) * (a + b + n * c) := by rw [he]
      _ = n * ((a * c * d * n) * (b * c * d * n) +
          (a * b * d) * (b * c * d * n) +
          (a * b * d) * (a * c * d * n)) := by ring
  refine ⟨hs, ?_, ?_, hcop⟩
  · simp
  · simp

end ESExperiment.SigmaSource
