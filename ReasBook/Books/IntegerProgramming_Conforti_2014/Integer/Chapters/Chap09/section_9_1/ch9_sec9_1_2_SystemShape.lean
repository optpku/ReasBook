/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SerializedBounded
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LeafDomain

/-! Checking the zero functional before the coordinate tests separates
inconsistent systems from nonempty unbounded systems. The zero-dimensional
case is decided directly by the leaf program. -/
namespace FlatnessBits.SystemShape
open Polynomial

inductive Kind where
  | empty
  | unbounded
  | compact
  deriving DecidableEq, Repr

def positive (n : ℕ) (xs : Bits) : Option (Kind × ℕ) := do
  let (z,t) ← ObjectiveProjection.zero n xs
  if z.isNone then return (.empty,t)
  else
    let (ok,u) ← SerializedBounded.fromBits (n+1) xs
    return (if ok then .compact else .unbounded,t+u)

def check : ℕ → Bits → Option (Kind × ℕ)
  | 0,xs => do
    let (ok,t) ← LeafDomain.run xs
    return (if ok then .compact else .empty,t)
  | n+1,xs => positive n xs

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def valid : Kind → Prop
  | .empty => rational_matrix_polyhedron A b = ∅
  | .unbounded => (rational_matrix_polyhedron A b).Nonempty ∧
      ¬ Bornology.IsBounded (rational_matrix_polyhedron A b)
  | .compact => IsCompact (rational_matrix_polyhedron A b) ∧
      (rational_matrix_polyhedron A b).Nonempty

theorem leaf (U : Matrix (Fin m) (Fin 0) ℚ) (v : Fin m → ℚ) :
    valid U v (if DomainTest.check U v then .compact else .empty) := by
  split
  · rename_i h
    obtain ⟨hi,hc⟩ := (DomainTest.check_iff U v).mp h
    exact ⟨hc,hi.mono interior_subset⟩
  · rename_i h
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨x,hx⟩
    have hu : rational_matrix_polyhedron U v = Set.univ :=
      Set.eq_univ_of_forall (fun y ↦ by rwa [Subsingleton.elim y x])
    apply h
    rw [DomainTest.check_iff,hu,interior_univ]
    exact ⟨Set.univ_nonempty,isCompact_univ⟩

theorem nonempty_case (hne : (rational_matrix_polyhedron A b).Nonempty) :
    valid A b (if BoundedTest.check A b then .compact else .unbounded) := by
  split
  · rename_i h
    exact ⟨BoundedTest.sound A b h,hne⟩
  · rename_i h
    refine ⟨hne,fun hb ↦ h (BoundedTest.complete A b hne ?_)⟩
    exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_polyhedron_le_set_local _ _,hb⟩

theorem positive_spec {t u : ℕ}
    (U : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ)
    (hz : ObjectiveProjection.zero n (system U v) = some (Projection.extrema U v 0, t))
    (hb : SerializedBounded.check U v = some (BoundedTest.check U v, u)) :
    ∃ a w, positive n (system U v) = some (a,w) ∧ w ≤ t+u ∧ valid U v a := by
  rcases ZeroImage.zero_cases U v with ⟨he,h⟩ | ⟨he,h⟩
  · exact ⟨.empty,t,by simp [positive,hz,he],Nat.le_add_right _ _,h⟩
  · unfold SerializedBounded.check at hb
    exact ⟨_,t+u,by simp [positive,hz,he,hb],le_rfl,nonempty_case U v h⟩

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ), ∃ a t,
    check n (system U v) = some (a,t) ∧
    t ≤ p.eval (rational_linear_system_encoding_size U v) ∧ valid U v a := by
  cases n with
  | zero =>
    refine ⟨5*X+6,?_⟩
    intro m U v
    obtain ⟨t,ht,hb⟩ := LeafDomain.certified U v
    rw [eval_add,eval_mul,eval_ofNat,eval_X,eval_ofNat]
    exact ⟨_,t,by simp [check,ht],hb,leaf U v⟩
  | succ n =>
    obtain ⟨p,hp⟩ := ObjectiveProjection.zero_bound n
    obtain ⟨q,hq⟩ := SerializedBounded.certified (n+1)
    refine ⟨p+q,?_⟩
    intro m U v
    obtain ⟨t,ht,hb⟩ := hp U v
    obtain ⟨u,hu,hc⟩ := hq U v
    obtain ⟨a,w,hw,he,hv⟩ := positive_spec U v ht hu
    rw [eval_add]
    exact ⟨a,w,hw,he.trans (Nat.add_le_add hb hc),hv⟩

theorem rejected {a : Kind} (hv : valid A b a) (h : a ≠ .compact) :
    DomainTest.check A b = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨hi,hc⟩ := (DomainTest.check_iff A b).mp he
  cases a with
  | empty => exact (hi.mono interior_subset).ne_empty hv
  | unbounded => exact hv.2 hc.isBounded
  | compact => exact h rfl

end FlatnessBits.SystemShape
