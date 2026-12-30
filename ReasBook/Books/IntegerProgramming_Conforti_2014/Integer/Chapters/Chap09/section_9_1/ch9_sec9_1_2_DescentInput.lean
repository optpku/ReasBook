/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentResult

/-! A single input word for the dimension-reduction part of Exercise 9.10.
Only a full-dimensional positive-dimensional residual is left pending.
The bound includes actual subroutine instructions, replay arithmetic and
the mathematical payload, excluding host control and unmetered operations. -/
namespace FlatnessBits.DescentInput
open DescentResult Polynomial LiftPath
open BranchSearch (points)

def run (xs : Bits) : Option ((Σ n, Result n) × ℕ) := do
  let (s, t) ← CanonicalInput.decode xs
  let (a, u) ← GlobalDescent.run s.A s.b xs
  let (r, w) ← finish a (t + u)
  return (⟨s.n, r⟩, w)

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

theorem textbook (n : ℕ) : ∃ q : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ), ∃ r t,
    run (system A b) = some (⟨n, r⟩, t) ∧ sound A b r ∧
    t + payload r ≤ q.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := CanonicalInput.encoded
  obtain ⟨q, hq⟩ := GlobalDescent.certified n
  let f := p.comp (5*X + C (2*n.size + 2)) + q
  refine ⟨budget n f, ?_⟩
  intro m A b
  obtain ⟨t, ht, hb⟩ := hp ⟨m, n, A, b⟩
  obtain ⟨a, u, hu, ha, hc⟩ := hq A b
  simp only [SystemReader.Input.encode] at ht hb
  have he : t + u + size a ≤ f.eval (rational_linear_system_encoding_size A b) := by
    unfold f
    rw [eval_add, eval_comp, Nat.add_assoc]
    refine Nat.add_le_add (hb.trans (evalMono p ?_)) hc
    rw [eval_add, eval_mul, eval_ofNat, eval_X, eval_C, ← Nat.add_assoc]
    exact (size_bounds A b).2
  obtain ⟨r, w, hw, hs, hy⟩ := finished A b a (t+u) ha f _ he
  refine ⟨r, w, ?_, hs, hy⟩
  rw [run]
  refine feed ht ?_
  refine feed hu ?_
  refine feed hw ?_
  rfl

theorem malformed (xs : Bits) : run xs = none ↔ SystemReader.decode xs = none := by
  rw [← CanonicalInput.agrees]
  cases h : CanonicalInput.decode xs with
  | none => simp [run, h]
  | some z =>
    obtain ⟨s, t⟩ := z
    have hx := CanonicalInput.sound _ _ _ h
    subst xs
    obtain ⟨m, n, A, b⟩ := s
    obtain ⟨_, hp⟩ := textbook n
    obtain ⟨r, w, hw, _⟩ := hp A b
    rw [SystemReader.Input.encode, hw]
    simp

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem valid {r : Result n} {t : ℕ}
    (h : run (system A b) = some (⟨n, r⟩, t)) : sound A b r := by
  obtain ⟨_, hp⟩ := textbook n
  obtain ⟨y, u, hu, hy, _⟩ := hp A b
  have e := (Prod.mk.inj (Option.some.inj (hu.symm.trans h))).1
  have : y = r := eq_of_heq (Sigma.mk.inj e).2
  exact this ▸ hy

theorem pending_spec {r : Residual n} {t : ℕ}
    (h : run (system A b) = some (⟨n, .pending r⟩, t)) :
    0 < r.s.n ∧ r.s.n ≤ n ∧
    IsCompact (rational_matrix_polyhedron r.s.A r.s.b) ∧
    (interior (rational_matrix_polyhedron r.s.A r.s.b)).Nonempty ∧
    (∃ y, r.ellipsoid = some y ∧ FrameRounding.Valid r.s.A r.s.b y) ∧
    (contains_integral_point (rational_matrix_polyhedron A b) ↔
      contains_integral_point (rational_matrix_polyhedron r.s.A r.s.b)) ∧
    ∀ z ∈ points r.s.A r.s.b, ∃ w, r.path.replay z = some w ∧ w.point ∈ points A b ∧
      w.trace.length + r.s.n = n ∧
      w.ticks ≤ (Binary.pathPolynomial n).eval (r.path.size + EncodingSize.integerVector z) := by
  have hv := valid A b h
  have hr := hv.2.2.1
  refine ⟨hv.1, hv.2.1, hr.1.1, hr.1.2.1, hv.2.2.2, hr.2.2, ?_⟩
  intro z hz
  obtain ⟨w, hw, hp, hb, hs, hd⟩ := DescentResult.recover A b r hr z hz
  exact ⟨w, hw, hp, hd, by rw [Binary.eval_pathPolynomial, ← hs]; exact hb.total⟩

end FlatnessBits.DescentInput
