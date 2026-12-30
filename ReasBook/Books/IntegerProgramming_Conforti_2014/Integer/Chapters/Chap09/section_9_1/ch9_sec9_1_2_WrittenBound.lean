/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueTransfer
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CanonicalInput
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_10

/-! A dimension-independent quadratic bound on the measured writers.
Charge one scan per nonempty field and use the sum of their lengths.
No bound on the number of matrix columns is assumed. -/
namespace FlatnessBits.WrittenBound
open Polynomial QueueFields QueueBuild SystemReader LiftPath BranchTape

def Bound (a b c : ℕ) (w : Output) (xs : Bits) : Prop :=
  ∃ t, w = (xs,t) ∧ t ≤ a*xs.length^2+b*xs.length+c

theorem concat {a b c d e f g : ℕ} {u v : Output} {x y : Bits}
    (h : Bound a b c u x) (j : Bound a d e v y) (hb : b ≤ f) (hd : d ≤ f)
    (hg : c + e + 3 ≤ g) : Bound a (f+2) g (cat u v) (x ++ y) := by
  obtain ⟨t,ht,bt⟩ := h
  obtain ⟨w,hw,bw⟩ := j
  rw [ht,hw]
  refine ⟨_,cat_spec _ _ _ _,?_⟩
  rw [List.length_append]
  have hs : a*x.length^2+a*y.length^2 ≤ a*(x.length+y.length)^2 := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  nlinarith [Nat.mul_le_mul_right x.length hb,Nat.mul_le_mul_right y.length hd]

theorem scan {α : Type} {a b c : ℕ} {emit : α → Output} {enc : α → Bits}
    (h : ∀ x, Bound a b c (emit x) (enc x)) (hne : ∀ x, enc x ≠ []) (xs : List α) :
    Bound (a+2) (b+c+3) 2 (QueueBuild.collect emit xs) (xs.flatMap enc) := by
  induction xs with
  | nil => exact ⟨2,by simp [QueueBuild.collect,RoutineRun.attached],by simp⟩
  | cons x xs ih =>
    obtain ⟨t,ht,bt⟩ := h x
    obtain ⟨u,hu,bu⟩ := ih
    rw [QueueBuild.collect,List.flatMap_cons,ht,hu]
    refine ⟨_,cat_spec _ _ _ _,?_⟩
    rw [List.length_append]
    have aux (l r : ℕ) (hl : 1 ≤ l) :
        (a*l^2+b*l+c)+((a+2)*r^2+(b+c+3)*r+2)+(2*(l+r)+3) ≤
          (a+2)*(l+r)^2+(b+c+3)*(l+r)+2 := by
      have hs := Nat.mul_le_mul_left a (show l^2+r^2 ≤ (l+r)^2 by nlinarith [Nat.zero_le (l*r)])
      have hlr : l+r+r^2 ≤ (l+r)^2 := by nlinarith [Nat.mul_le_mul_right r hl, Nat.mul_le_mul_left l hl]
      nlinarith [Nat.mul_le_mul_left (c+3) hl]
    exact (Nat.add_le_add_right (Nat.add_le_add bt bu) _).trans
      (aux _ _ (List.length_pos_of_ne_nil (hne x)))

theorem signed (z : ℤ) : Bound 48 101 51 (SignedVectorWriter.put z) (integer z) := by
  obtain ⟨t,h,b⟩ := SignedVectorWriter.signed z
  refine ⟨t,h,b.trans ?_⟩
  simp only [SignedOutput.bound,eval_add,eval_mul,eval_X,eval_ofNat,eval_one]
  exact le_of_eq (by ring)

theorem small (d : ℕ) : Bound 48 5 0 (QueueSystem.natWord d) (natural d) := by
  obtain ⟨t,h,b⟩ := QueueSystem.nat_spec d
  refine ⟨t,h,b.trans ?_⟩
  rw [eval_mul,eval_ofNat,eval_X,Nat.add_zero]
  exact Nat.le_add_left _ _

theorem entry (q : ℚ) : Bound 48 103 54 (QueueSystem.entry q) (rational q) :=
  concat (signed _) (small _) le_rfl (by decide) le_rfl

theorem system_bound (s : Input) : Bound 50 162 8 (QueueSystem.emit s) s.encode := by
  have hm : Bound 48 7 3 (cat (QueueSystem.natWord s.m) (QueueSystem.natWord s.n))
      (natural s.m ++ natural s.n) := concat (small _) (small _) le_rfl le_rfl le_rfl
  obtain ⟨u,hu,bu⟩ := hm
  have hd : Bound 50 7 3 (cat (QueueSystem.natWord s.m) (QueueSystem.natWord s.n))
      (natural s.m ++ natural s.n) := ⟨u,hu,by nlinarith⟩
  have ha := scan entry (by intro q; simp [rational,integer]) (QueueSystem.data s)
  have hh := concat (f:=160) (g:=8) hd ha (by decide) (by decide) (by decide)
  simpa only [QueueSystem.emit,Input.encode,system,QueueSystem.data,List.flatMap_append,
    List.flatMap_assoc,List.append_assoc,rationals] using hh

theorem path {n k : ℕ} (p : LiftPath.Path k n) :
    Bound 50 155 2 (QueuePathWriter.emit p) (ResidualPath.encode p) := by
  rw [← QueuePathWriter.data]
  exact scan signed (fun _ ↦ List.cons_ne_nil _ _) _

theorem field_bound (e : Option Bits) : Bound 50 4 0 (field e) (ResidualFrame.pack e) := by
  obtain ⟨t,h,b⟩ := QueueOutput.field_bound e
  refine ⟨t,h,b.trans ?_⟩
  rw [eval_mul,eval_ofNat,eval_X,Nat.add_zero]
  exact Nat.le_add_left _ _

theorem record {k : ℕ} (r : Residual k) :
    Bound 50 166 16 (QueueOutput.item r) (ResidualStorage.record r) :=
  concat (f:=164) (concat (f:=162) (g:=13) (system_bound r.s) (path r.path)
    le_rfl (by decide) le_rfl) (field_bound r.ellipsoid) le_rfl (by decide) le_rfl

theorem store {k : ℕ} (ts : Queue k) (tail : Bits) :
    ∃ t, QueueOutput.store ts tail = (ResidualStorage.encode ts ++ tail,t) ∧
      t ≤ 52*(ResidualStorage.encode ts).length^2 + 195*(ResidualStorage.encode ts).length +
        13 + 4*tail.length := by
  obtain ⟨t,ht,bt⟩ := scan (record (k:=k))
    (fun r h ↦ ResidualStorage.nonempty r [] (by rw [h]; rfl)) ts
  change QueueOutput.emit ts = (ResidualStorage.encode ts,t) at ht
  change t ≤ 52*(ResidualStorage.encode ts).length^2 + 185*(ResidualStorage.encode ts).length+2 at bt
  rw [QueueOutput.store,ht]
  simp only [QueueOutput.pushed]
  exact ⟨_,rfl,by omega⟩

noncomputable def readerBudget : Polynomial ℕ :=
  (2*X+X*ReducedInput.limit) + (50*X^2+169*X+15)

theorem canonical (s : Input) : ∃ t, CanonicalInput.decode s.encode = some (s,t) ∧
    t ≤ readerBudget.eval s.encode.length := by
  obtain ⟨u,hu,bu⟩ := PolyReader.parse_spec ReducedInput.fraction ReducedInput.limit
    ReducedInput.polynomial s []
  rw [List.append_nil] at hu
  obtain ⟨v,hv,bv⟩ := system_bound s
  refine ⟨_,CanonicalInput.execution s hu,?_⟩
  rw [hv,readerBudget,eval_add]
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat] at bu ⊢
  omega

/-- Uniform for all compact systems, with no supplied bound on dimension,
number of inequalities or numerator/denominator widths. -/
theorem textbook : ∃ p : Polynomial ℕ, ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ t, CanonicalInput.decode (system A b) = some (⟨m,n,A,b⟩, t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  refine ⟨readerBudget.comp (7*X+2),?_⟩
  intro m n A b hc
  obtain ⟨t,ht,hb⟩ := canonical ⟨m,n,A,b⟩
  refine ⟨t,ht,hb.trans ?_⟩
  rw [eval_comp,eval_add,eval_mul,eval_ofNat,eval_X,eval_ofNat]
  exact evalMono _ (compact_size_bound A b hc)

theorem square : ∃ p : Polynomial ℕ, ∀ {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ),
    ∃ t, CanonicalInput.decode (system A b) = some (⟨n,n,A,b⟩, t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  refine ⟨readerBudget.comp (7*X+2),?_⟩
  intro n A b
  obtain ⟨t,ht,hb⟩ := canonical ⟨n,n,A,b⟩
  refine ⟨t,ht,hb.trans ?_⟩
  rw [eval_comp,eval_add,eval_mul,eval_ofNat,eval_X,eval_ofNat]
  apply evalMono
  have hn : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self)
  have hs : n ≤ rational_linear_system_encoding_size A b :=
    (vector_size_ge b).trans (Nat.le_add_left _ _)
  exact (size_bounds A b).2.trans (by omega)

end FlatnessBits.WrittenBound
