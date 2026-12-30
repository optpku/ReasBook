/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameSearch
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordShapeInverse
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordBackMap

/-! Rational rounding with aspect ratio n+1 on the original system.
The bound is for the arithmetic programs and the actual output length,
for each fixed dimension. Host list, decoding and control costs are separate. -/
namespace FlatnessBits.FrameRounding
open FrameDet Polynomial FlatnessGeometry
open Columns (Shape)
open scoped Matrix
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def solve : Option (Bits × ℕ × ℕ) := do
  let ((B,u),(D,a),c,t) ← FrameSearch.run A b
  let (W,r) ← WordShapeInverse.run B
  let ((F,q),s) ← WordBackMap.run B W u D a
  return (system F q,c,t+r+s)

def Valid (y : Bits) : Prop :=
  ∃ (C : Shape n) (a : Point n), IsUnit C.det ∧
    E (innerMatrix C) a ⊆ rational_matrix_polyhedron A b ∧
    rational_matrix_polyhedron A b ⊆ E C a ∧
    y = system (innerMatrix C) a ∧
    SystemReader.decode y = some ⟨n,n,innerMatrix C,a⟩

theorem transported (B : Shape n) (u : Point n) (C : Shape n) (a : Point n)
    (hd : IsUnit B.det)
    (he : ExactRounding.check (A * B) (b - A *ᵥ u) C a = true) :
    Valid A b (system (innerMatrix C * Checked.shapeInverse B) (u + B *ᵥ a)) := by
  have h := (ExactRounding.check_iff _ _ _ _).mp (AffinePullback.check u B hd A b C a he)
  refine ⟨_,_,h.1,h.2.1,h.2.2,?_,?_⟩
  · rw [innerMatrix,Matrix.smul_mul]
    rfl
  · rw [innerMatrix,Matrix.smul_mul]
    exact SystemReader.decode_encode ⟨n,n,innerMatrix (C * Checked.shapeInverse B),u + B *ᵥ a⟩

theorem polynomial (d : ℕ) : ∃ (p : Polynomial ℕ) (k : ℕ), ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    (interior (rational_matrix_polyhedron U v)).Nonempty →
    IsCompact (rational_matrix_polyhedron U v) →
    ∃ y c t, solve U v = some (y,c,t) ∧ Valid U v y ∧ c ≤ k ∧
      t + y.length ≤ p.eval (VertexBudget.size U v) := by
  obtain ⟨f,k,hf⟩ := FrameSearch.polynomial d
  obtain ⟨g,hg⟩ := WordShapeInverse.polynomial d
  obtain ⟨q,hq⟩ := WordBackMap.polynomial d
  let l := f + g.comp f
  refine ⟨l + q.comp l,k,?_⟩
  intro r U v hi hc
  obtain ⟨B,u,C,a,c,t,he,hd,hcheck,hc',ht⟩ := hf U v hi hc
  let W := Checked.shapeInverse B
  let s := VertexBudget.size U v
  let D := innerMatrix C
  refine ⟨system (D * W) (u + B *ᵥ a),c,
    t+WordShapeInverse.cost B+WordBackMap.cost B W u D a,?_,
    transported U v B u C a hd hcheck,hc',?_⟩
  · simp only [solve,he,Option.bind_eq_bind,Option.bind_some,
      WordShapeInverse.execution B hd,WordBackMap.execution]
    rfl
  · have hb : rational_matrix_encoding_size B ≤ f.eval s := by
      unfold s
      omega
    have hw : WordShapeInverse.cost B + rational_matrix_encoding_size W ≤ g.eval (f.eval s) :=
      (hg B hd).trans (evalMono _ hb)
    have heval : l.eval s = f.eval s + g.eval (f.eval s) := by simp only [l,eval_add,eval_comp]
    have hz : t + WordShapeInverse.cost B + (rational_matrix_encoding_size B +
        rational_matrix_encoding_size W + EncodingSize.rationalVector u +
        rational_linear_system_encoding_size D a) ≤ l.eval s := by
      rw [heval]
      change t + _ + _ + rational_linear_system_encoding_size D a ≤ f.eval s at ht
      omega
    have hq' := (hq B W u D a).trans (evalMono _ ((Nat.le_add_left _ _).trans hz))
    rw [eval_add,eval_comp]
    change _ ≤ l.eval s + q.eval (l.eval s)
    omega

def run (xs : Bits) : Option (Option (Bits × ℕ) × ℕ) := do
  let a ← SystemReader.decode xs
  let (ok,t) ← WordDomain.check a.A a.b
  if !ok then return (none,t)
  let (y,c,r) ← solve a.A a.b
  return (some (y,c),t+r)

theorem certified (d : ℕ) : ∃ (p : Polynomial ℕ) (k : ℕ), ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    ∃ ans t, run (system U v) = some (ans,t) ∧
      t + ans.elim 0 (fun z ↦ z.1.length) ≤ p.eval (system U v).length ∧
      match ans with
      | none => ¬ ((interior (rational_matrix_polyhedron U v)).Nonempty ∧
          IsCompact (rational_matrix_polyhedron U v))
      | some (y,c) => Valid U v y ∧ c ≤ k := by
  obtain ⟨f,k,hf⟩ := polynomial d
  obtain ⟨g,hg⟩ := WordDomain.polynomial d
  refine ⟨g + f.comp (C d + X),k,?_⟩
  intro r U v
  have he : SystemReader.decode (system U v) = some ⟨r,d,U,v⟩ :=
    SystemReader.decode_encode ⟨r,d,U,v⟩
  simp only [run,he,Option.bind_eq_bind,Option.bind_some,WordDomain.execution,
    eval_add,eval_comp,eval_X,eval_C]
  cases h : DomainTest.check U v with
  | false =>
    exact ⟨none,_,rfl,Nat.add_le_add (hg U v) (Nat.zero_le _),
      fun hh ↦ Bool.false_ne_true (h.symm.trans ((DomainTest.check_iff U v).mpr hh))⟩
  | true =>
    obtain ⟨hi,hc⟩ := (DomainTest.check_iff U v).mp h
    obtain ⟨y,c,t,hs,hv,hk,ht⟩ := hf U v hi hc
    refine ⟨some (y,c),WordDomain.cost U v+t,?_,?_,hv,hk⟩
    · rw [hs]
      rfl
    · rw [Nat.add_assoc]
      exact Nat.add_le_add (hg U v) (ht.trans (evalMono f
        (Nat.add_le_add_left (size_bounds U v).1 d)))

end FlatnessBits.FrameRounding
