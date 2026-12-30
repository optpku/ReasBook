/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SystemShape
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UniformRows

/-! The shape test and row scan read the same original bit string.
Only a nonempty compact system needs the scan for constant rows. -/
namespace FlatnessBits.SerializedDomain
open Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def check (xs : Bits) : Option (Bool × ℕ) := do
  let (kind,t) ← SystemShape.check n xs
  match kind with
  | .empty | .unbounded => return (false,t)
  | .compact =>
    let (ok,u) ← UniformRows.check A b xs
    return (ok,t+u)

theorem account {t k : ℕ} {a : SystemShape.Kind}
    (ht : SystemShape.check n (system A b) = some (a, t))
    (hv : SystemShape.valid A b a)
    (hr : IsCompact (rational_matrix_polyhedron A b) →
      (rational_matrix_polyhedron A b).Nonempty → ∃ v,
      UniformRows.check A b (system A b) = some (DomainTest.noFixed A b, v) ∧ v ≤ k) :
    ∃ w, check A b (system A b) = some (DomainTest.check A b,w) ∧ w ≤ t+k := by
  cases a with
  | empty | unbounded =>
    have he := SystemShape.rejected A b hv (by decide)
    exact ⟨t,by simp [check,ht,he],Nat.le_add_right _ _⟩
  | compact =>
    obtain ⟨u,hu,hb⟩ := hr hv.1 hv.2
    have h₁ := BoundedTest.complete A b hv.2 hv.1
    have h₂ := (ZeroImage.zero_pair A b).mpr hv.2
    exact ⟨t+u,by simp [check,ht,hu,DomainTest.check,h₁,h₂],Nat.add_le_add_left hb _⟩

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ), ∃ t,
    check U v (system U v) = some (DomainTest.check U v,t) ∧ t ≤ p.eval (system U v).length := by
  obtain ⟨p,hp⟩ := SystemShape.certified n
  obtain ⟨q,hq⟩ := UniformRows.certified n
  refine ⟨p+q,?_⟩
  intro m U v
  obtain ⟨a,t,ht,hb,hv⟩ := hp U v
  obtain ⟨w,hw,he⟩ := account U v ht hv (hq U v)
  rw [eval_add]
  exact ⟨w,hw,he.trans (Nat.add_le_add_right (hb.trans (evalMono _ (size_bounds U v).1)) _)⟩

theorem specification : (∃ t, check A b (system A b) = some (true,t)) ↔
    (interior (rational_matrix_polyhedron A b)).Nonempty ∧
      IsCompact (rational_matrix_polyhedron A b) := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨t,ht,_⟩ := hp A b
  rw [ht,← DomainTest.check_iff]
  simp

end FlatnessBits.SerializedDomain
