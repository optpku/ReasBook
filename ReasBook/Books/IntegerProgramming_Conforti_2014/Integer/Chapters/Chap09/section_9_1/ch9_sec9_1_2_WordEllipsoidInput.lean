/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordEllipsoid
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CanonicalInput

/-! Canonical square inputs for Remark 9.9. The bound here accounts for
the input routines. The solver's arithmetic subtotal is added separately. -/
namespace FlatnessBits.WordEllipsoidInput
open SystemReader Polynomial
variable {n : ℕ} (C : Columns.Shape n) (a : Fin n → ℚ)

def run (xs : Bits) : Option (Bits × ℕ) := do
  let (s,t) ← CanonicalInput.decode xs
  if h : s.n = s.m then
    let D : Columns.Shape s.m := h ▸ s.A
    (WordEllipsoid.run D s.b).map fun z ↦ (z.1,t + z.2)
  else none

def cost := ((CanonicalInput.decode (system C a)).map Prod.snd).getD 0

theorem checked : CanonicalInput.decode (system C a) = some (⟨n,n,C,a⟩, cost C a) := by
  obtain ⟨_,hp⟩ := CanonicalInput.encoded
  obtain ⟨t,ht,_⟩ := hp ⟨n,n,C,a⟩
  simp only [Input.encode] at ht
  simp [cost,ht]

theorem execution : run (system C a) =
    (WordEllipsoid.run C a).map (fun z ↦ (z.1, cost C a + z.2)) := by
  simp [run,checked]

theorem polynomial (n : ℕ) : ∃ p : Polynomial ℕ, ∀ (C : Columns.Shape n) (a : Fin n → ℚ),
    cost C a ≤ p.eval (rational_linear_system_encoding_size C a) := by
  obtain ⟨p,hp⟩ := CanonicalInput.encoded
  refine ⟨p.comp (2 * X + Polynomial.C (n*n+n+2*n.size+2*n.size+2)), ?_⟩
  intro C a
  obtain ⟨t,ht,hb⟩ := hp ⟨n,n,C,a⟩
  simp only [Input.encode] at ht hb
  rw [system_length] at hb
  simpa only [cost, ht, Option.map_some, Option.getD_some, eval_comp, eval_add, eval_mul,
    eval_ofNat, eval_X, eval_C, Nat.add_assoc] using hb

theorem nonsquare {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (h : n ≠ m) :
    run (system A b) = none := by
  obtain ⟨_,hp⟩ := CanonicalInput.encoded
  obtain ⟨t,ht,_⟩ := hp ⟨m,n,A,b⟩
  simp only [Input.encode] at ht
  simp [run,ht,h]

theorem malformed (xs : Bits) (h : SystemReader.decode xs = none) : run xs = none := by
  rw [← CanonicalInput.agrees] at h
  cases he : CanonicalInput.decode xs with
  | none => simp [run,he]
  | some z => simp [he] at h

theorem singular (hc : C.det = 0) : run (system C a) = none := by
  rw [execution, WordEllipsoid.singular C a hc]
  rfl

end FlatnessBits.WordEllipsoidInput
