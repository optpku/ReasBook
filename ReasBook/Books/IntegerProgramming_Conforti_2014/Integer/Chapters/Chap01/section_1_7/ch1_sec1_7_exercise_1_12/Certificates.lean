/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_12.Constraints

/-! Exercise 1.12 (i)–(iii): polynomial checks for real feasibility and
optimality with rational data. Problem instances use binary dimension
headers. A zero-row system is handled before allocating a vector. -/
namespace ChapterOneCheck.LP
open Matrix EncodingSize Polynomial

/-- Force the constructed table once. Each row and each scalar are
copied into a vector. Later scans do not re-evaluate the reduction. -/
def materialize (s : Pack) : Pack :=
  let a := Vector.ofFn fun i => Vector.ofFn (s.sys.A i)
  let b := Vector.ofFn s.sys.b
  ⟨s.n,s.sys.m,fun i j => (a.get i).get j,fun i => b.get i⟩

@[simp] lemma materialize_eq (s : Pack) : materialize s = s := by
  simp [materialize]

abbrev Job := Pack × ℕ

/-- Dense signed table construction from source width L. Each output
field is a copy, sign reversal, zero, unit, or a previously computed
scalar. Reserve source scans for indexing, splitting the appended row
blocks, selecting and transferring a field, and writing the destination.
The extra row and column cover headers and right-hand sides. -/
def emit (L : ℕ) (s : Pack) : Job :=
  (materialize s,(s.sys.m+1)*((s.n+1)*(12*(L+3))))

def charge (z : Job) := extent z.1 + z.2

lemma emit_le (s : Pack) {L t u : ℕ} (hl : L ≤ t) (hs : extent s ≤ u) :
    charge (emit L s) ≤ u + (u+1)*((u+1)*(12*(t+3))) := by
  have hm := (size_rows s).trans hs
  have hn := (size_cols s).trans hs
  simp only [charge, emit, materialize_eq]
  gcongr

def negate (z : Job) : Job :=
  let u := emit (extent z.1) (opposite z.1)
  (u.1,z.2+u.2)

lemma negate_spec (z : Job) : Feas (negate z).1 ↔ ¬ Feas z.1 := by
  simp only [negate,emit,materialize_eq,opposite_spec]

noncomputable def negatePoly : Polynomial ℕ :=
  let u := (4*(X+3)+2)^3
  X + (u + (u+1)*((u+1)*(12*(X+3))))

lemma negate_cost (z : Job) : charge (negate z) ≤ negatePoly.eval (charge z) := by
  have hs : extent z.1 ≤ charge z := Nat.le_add_right _ _
  have ht : z.2 ≤ charge z := Nat.le_add_left _ _
  have he := emit_le (opposite z.1) hs (opposite_size z.1 hs)
  rw [show charge (negate z) = z.2 + charge (emit (extent z.1) (opposite z.1)) by
    simp only [negate, charge]; ring]
  simpa only [negatePoly,eval_add,eval_mul,eval_X,eval_one,eval_ofNat,eval_pow] using
    (Nat.add_le_add ht he)

variable {I : Type} {L : I → ℕ} {Q : I → Prop}

/-- No equations or correctness assumptions are stored in a certificate.
The subtype restricts only the permitted binary length. -/
abbrev Cert (f : I → Job) (B : I → ℕ) (i : I) :=
  {x : Fin (f i).1.n → ℚ // rationalVector x ≤ B i}

def check (z : Job) (x : Fin z.1.n → ℚ) : Test :=
  let ans := z.1.sys.check x
  (ans.1,z.2+ans.2)

lemma check_spec (z : Job) (x : Fin z.1.n → ℚ) :
    (check z x).1 = true ↔ rm z.1.sys.A *ᵥ rv x ≤ rv z.1.sys.b :=
  (System.check_spec _ _).trans (qc _ _)

noncomputable def time (p : Polynomial ℕ) : Polynomial ℕ :=
  let t := p + X
  p + (t*(2*(100*(5*t+3+3)^4)+1+t+2)+1)

lemma time_le (z : Job) (x : Fin z.1.n → ℚ) (p : Polynomial ℕ) {l : ℕ}
    (hs : charge z ≤ p.eval l) : (check z x).2 ≤ (time p).eval (l + rationalVector x) := by
  let a := l + rationalVector x
  have h : charge z ≤ p.eval (l + rationalVector x) := hs.trans (poly_mono p (Nat.le_add_right l (rationalVector x)))
  have h1 : z.2 ≤ p.eval a := (Nat.le_add_left _ _).trans h
  have h2 : z.1.sys.bitsOf ≤ p.eval a + a := by
    unfold a
    unfold charge extent at h
    omega
  have h3 : rationalVector x ≤ p.eval a + a := by unfold a; omega
  simpa only [check,time, System.limit,QueryBits.bound, eval_add,eval_mul,eval_one,eval_X,
    eval_ofNat,eval_pow,a] using Nat.add_le_add h1 (System.check_cost _ _ h2 h3)

lemma certificates (f : I → Job) (p : Polynomial ℕ) (size : ∀ i, charge (f i) ≤ p.eval (L i)) :
    ∃ q : Polynomial ℕ, ∀ i, Feas (f i).1 ↔
      ∃ w : Cert f (fun j => q.eval (L j)) i, (check (f i) w.val).1 = true := by
  obtain ⟨q,hq⟩ := small_point
  refine ⟨q.comp p,?_⟩
  intro i
  constructor
  · intro hf
    obtain ⟨x,hx,hb⟩ := hq _ hf
    have hs : extent (f i).1 ≤ p.eval (L i) := (Nat.le_add_right _ _).trans (size i)
    exact ⟨⟨x,by dsimp only; rw [eval_comp]; exact hb.trans (poly_mono q hs)⟩,(System.check_spec _ _).mpr hx⟩
  · rintro ⟨w,hw⟩
    exact ⟨rv w.val,(check_spec _ _).mp hw⟩

theorem classify (f : I → Job) (p : Polynomial ℕ)
    (size : ∀ i, charge (f i) ≤ p.eval (L i)) (spec : ∀ i, Q i ↔ Feas (f i).1) :
    (problem L Q).inNP ∧ (problem L Q).inCoNP := by
  constructor
  · obtain ⟨q,hq⟩ := certificates f p size
    exact np (C := Cert f (fun i => q.eval (L i))) (fun _ w => rationalVector w.val)
      (fun i w => check (f i) w.val) q (time p) (fun _ w => w.property)
      (fun i w => time_le _ _ _ (size i)) (fun i => (spec i).trans (hq i))
  · let g := fun i => negate (f i)
    have sz (i) : charge (g i) ≤ (negatePoly.comp p).eval (L i) := by
      rw [eval_comp]
      exact (negate_cost _).trans (poly_mono negatePoly (size i))
    obtain ⟨q,hq⟩ := certificates g _ sz
    exact co (C := Cert g (fun i => q.eval (L i))) (fun _ w => rationalVector w.val)
      (fun i w => check (g i) w.val) q (time (negatePoly.comp p)) (fun _ w => w.property)
      (fun i w => time_le _ _ _ (sz i))
      (fun i => (not_congr (spec i)).trans ((negate_spec _).symm.trans (hq i)))

/-- Either an always true or an always false zero-dimensional system. -/
def constant (b : Bool) : Pack := ⟨0,rowLe 0 (if b then 0 else -1)⟩

lemma constant_spec (b : Bool) : Feas (constant b) ↔ b = true := by
  constructor
  · rintro ⟨x,h⟩
    have a := h (0 : Fin 1)
    cases b <;> simp [constant,rowLe,rm,rv,Matrix.mulVec,dotProduct] at a ⊢ <;> norm_num at a
  · rintro rfl
    refine ⟨0,fun j => ?_⟩
    simp [constant,rowLe,rv,Matrix.mulVec,dotProduct]

lemma constant_size (b : Bool) : extent (constant b) ≤ 5 := by
  cases b <;> simp [constant,rowLe,extent,System.bitsOf,rationalMatrix,rationalVector,rational]

def bits (s : Pack) := s.n.size + s.sys.bitsOf + 2

def Equalities (s : Pack) := ∃ x, rm s.sys.A *ᵥ x = rv s.sys.b

def convert (eqs : Bool) (s : Pack) : Job :=
  let a := if s.sys.m = 0 then constant true
    else if eqs then (⟨s.n,equations s.sys⟩ : Pack) else s
  emit (bits s) a

lemma convert_spec (eqs : Bool) (s : Pack) :
    (if eqs then Equalities s else Feas s) ↔ Feas (convert eqs s).1 := by
  simp only [convert, emit, materialize_eq]
  by_cases hm : s.sys.m = 0
  · rw [if_pos hm,constant_spec]
    have empty : ∀ j : Fin s.sys.m, False := fun j => by have := j.isLt; omega
    cases eqs
    · exact iff_of_true ⟨0,fun j => (empty j).elim⟩ rfl
    · exact iff_of_true ⟨0,funext fun j => (empty j).elim⟩ rfl
  · rw [if_neg hm]
    cases eqs
    · rfl
    · exact exists_congr fun x => (eq_spec s.sys x).symm

noncomputable def convertPoly : Polynomial ℕ :=
  let u := (4*(X+1)+2)^3
  u + (u+1)*((u+1)*(12*(X+3)))

lemma convert_cost (eqs : Bool) (s : Pack) :
    charge (convert eqs s) ≤ convertPoly.eval (bits s) := by
  simp only [convertPoly,eval_add,eval_mul,eval_X,eval_one,eval_pow,eval_ofNat]
  unfold convert
  apply emit_le _ le_rfl
  split
  · exact (constant_size true).trans (by nlinarith [Nat.zero_le ((bits s)^2),Nat.zero_le ((bits s)^3)])
  next hm =>
    have hn := (dimension _).trans (row s.sys.A ⟨0,Nat.pos_of_ne_zero hm⟩)
    have he : extent s ≤ 2*(bits s + 1) := by unfold extent bits System.bitsOf; omega
    split
    · exact Fits.extent_le (((own s).eq).mono (by omega))
    · exact Fits.extent_le ((own s).mono (by omega))

theorem exercise_1_12_i : (problem bits Equalities).inNP ∧ (problem bits Equalities).inCoNP :=
  classify (convert true) convertPoly (convert_cost true) (convert_spec true)

theorem exercise_1_12_ii : (problem bits Feas).inNP ∧ (problem bits Feas).inCoNP :=
  classify (convert false) convertPoly (convert_cost false) (convert_spec false)

end ChapterOneCheck.LP
