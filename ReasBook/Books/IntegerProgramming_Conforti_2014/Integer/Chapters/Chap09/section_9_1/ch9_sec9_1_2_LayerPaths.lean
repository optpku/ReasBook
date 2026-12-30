/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerLedger

/-! Every path returned by compact descent is injective on the entire
integer space, including when several fixed rows have been removed.
No geometric promise on the word supplied to the machine is needed. -/
namespace FlatnessBits.LayerPaths
open BranchSearch LiftPath FixedDescent
open scoped Matrix
variable {m n : ℕ}

theorem restore_injective (c : Cut n) (h : IsUnit c.T.det) (o : Fin (n + 1) → ℤ) :
    Function.Injective (restore c.D o) := by
  have he : (c.T⁻¹).submatrix Fin.succ id * c.D = 1 := by
    rw [Cut.D, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.nonsing_inv_mul c.T h, Matrix.submatrix_one _ (Fin.succ_injective n)]
  intro y v hy
  have hd : c.D *ᵥ y = c.D *ᵥ v := add_left_cancel hy
  have hu := congrArg (fun z ↦ (c.T⁻¹).submatrix Fin.succ id *ᵥ z) hd
  simpa only [Matrix.mulVec_mulVec, he, Matrix.one_mulVec] using hu

def Good (a : Answer n) := ∀ r, a = some r → Function.Injective r.path.apply

theorem lifted (c : Cut n) (h : IsUnit c.T.det) (o : Fin (n + 1) → ℤ)
    {a : Answer n} (ha : Good a) : Good (push c.D o a) := by
  intro r hr
  rcases a with _|s
  · contradiction
  change some (s.push c.D o) = some r at hr
  cases hr
  exact (restore_injective c h o).comp (ha s rfl)

def Safe (f : Runner m n) := ∀ A b xs a t, f A b xs = some (a, t) → Good a

theorem fixed {f : Runner m n} (hf : Safe f)
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (xs : Bits) (i : Fin m) (a : Answer (n + 1)) (t : ℕ)
    (h : descend f A b i xs = some (a, t)) : Good a := by
  unfold descend at h
  rcases hv : MeasuredSelection.run n (A i) xs with _|⟨⟨d,l,_|j⟩,v⟩ <;> rw [hv] at h
  · contradiction
  · cases h; intro r hr; contradiction
  obtain ⟨_,hr⟩ := RowTransform.cut_bound
  obtain ⟨w,hw,_⟩ := hr d l l
  simp only [Option.bind_eq_bind,Option.bind_some,RowTransform.translation,hw] at h
  let c := makeCut d l l
  rcases ho : OriginWords.run c j with _|⟨o,e⟩ <;> rw [ho] at h
  · contradiction
  simp only [Option.bind_some, Option.pure_def] at h
  rcases hu : ChildArithmetic.fromOrigin c A b o with _|⟨⟨M,r⟩,u⟩ <;> rw [hu] at h
  · contradiction
  simp only [Option.bind_some] at h
  rcases he : EmitSystem.run ⟨m,n,M,r⟩ with _|⟨ys,z⟩ <;> rw [he] at h
  · contradiction
  simp only [Option.bind_some,ChildTape.call] at h
  rcases hy : ChildTape.read m n ys with _|⟨⟨B,s⟩,k⟩ <;> rw [hy] at h
  · contradiction
  simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def] at h
  rcases ht : f B s ys with _|⟨x,p⟩ <;> rw [ht] at h
  · contradiction
  cases h
  exact lifted c (NormalForm.transform_spec d).1 o (hf _ _ _ _ _ ht)

theorem run (m n : ℕ) : Safe (CompactDescent.run (m := m) (n := n)) := by
  induction n with
  | zero =>
    intro A b xs a t h
    rw [CompactDescent.run, CompactDescent.leaf] at h
    rcases he : LeafDomain.run xs with _|⟨_|_,u⟩ <;> rw [he] at h
    · contradiction
    · cases h; intro r hr; contradiction
    · cases h; intro r hr; cases hr; exact Function.injective_id
  | succ n ih =>
    intro A b xs a t h
    rw [CompactDescent.run, CompactDescent.advance] at h
    rcases he : RowClassification.inspect A b xs with _|⟨v,u⟩ <;> rw [he] at h
    · contradiction
    simp only [Option.bind_eq_bind,Option.bind_some] at h
    cases v with
    | empty => cases h; intro r hr; contradiction
    | unbounded => contradiction
    | full =>
      rw [CompactDescent.after] at h
      rcases hy : NormalizedRounding.solve A b with _|⟨y,z,w⟩ <;> rw [hy] at h
      · contradiction
      cases h; intro r hr; cases hr; exact Function.injective_id
    | fixed i =>
      rw [CompactDescent.after] at h
      rcases hy : descend CompactDescent.run A b i xs with _|⟨x,w⟩ <;> rw [hy] at h
      · contradiction
      cases h
      exact fixed ih A b xs i _ w hy

end FlatnessBits.LayerPaths
