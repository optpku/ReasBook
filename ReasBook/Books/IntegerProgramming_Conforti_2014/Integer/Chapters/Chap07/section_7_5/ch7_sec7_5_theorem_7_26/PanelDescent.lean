/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PanelStage

/-! Repeated reduction from page 322. The callback and coordinate
substitutions are the only information passed to the smaller problem. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery Opaque Eliminate
variable {n H S U W K N j : ℕ}

def back (h : Chart n) : Answer n → Answer (n+1) × ℕ
  | .no => (.no,2)
  | .stuck => (.stuck,2)
  | .yes q =>
    let x := extend h q
    (.yes x.1,x.2+2)

def returnCost (ρ : Polynomial ℕ) (N S W K : ℕ) :=
  ρ.eval (N+S+N*unitsCost (W+N*K))+2

lemma back_ok {ρ : Polynomial ℕ} (ha : Arithmetic ρ)
    {h : Chart n} {P : Set (V (n+1))} {z : Answer n} (hv : h.Valid P)
    (hs : size h ≤ S) (hn : n ≤ N) (hk : growth N S ≤ K)
    (hz : Sound (reduced h P) (W+n*K) z) :
    Sound P (W+(n+1)*K) (back h z).1 ∧ (back h z).2 ≤ returnCost ρ N S W K := by
  cases z with
  | stuck => exact False.elim hz
  | no => exact ⟨(empty_ok hv).mp hz,Nat.le_add_left _ _⟩
  | yes q =>
    have hh := extend_height h hs hz.2
    have hw := (hz.2.mono (Nat.add_le_add_left (Nat.mul_le_mul_right K hn) W)).bits.1
    have hl := hw.trans (Nat.mul_le_mul_right _ hn)
    have ht := (ha n (size h) (rationalVector q)).trans
      (poly_mono ρ (Nat.add_le_add (Nat.add_le_add hn hs) hl))
    have he := (growth_mono hn S).trans hk
    refine ⟨⟨?_,hh.mono (by rw [Nat.succ_mul]; omega)⟩,Nat.add_le_add_right
      ((extend_le h q).2.trans (le_trans (by omega) ht)) 2⟩
    change realVec (extend h q).1 ∈ P
    rw [extend_eq]
    exact hz.1

def descend (H : ℕ) : (n : ℕ) → Source (n+1) → Answer (n+1) × ℕ
  | 0,p => line H p
  | n+1,p =>
    let a := stage H p
    match a.1 with
    | .done v => (v,a.2+2)
    | .lower h =>
      let z := descend H n (compile h p)
      let y := back h z.1
      (y.1,a.2+2+z.2+y.2)

def layer (ρ : Polynomial ℕ) (N S W K : ℕ) := W+S+2+returnCost ρ N S W K

theorem descend_ok {α β ρ : Polynomial ℕ} (ha : Geometry α) (hb : Work β)
    (hc : Arithmetic ρ) (hs : α.eval (N+H) ≤ S) (hk : growth N S ≤ K)
    (hw : β.eval (N+H+(U+N*perCall ρ N S S U K)) ≤ W)
    (n : ℕ) {j : ℕ} (hn : n+1+j = N) {P : Set (V (n+1))} (hh : Reduce.Hull P H)
    (p : Source (n+1)) (ho : ∀ q, Separates P q (p.ask q).1)
    (hu : Limited (S+(n+1)*K) (U+j*K) (U+j*perCall ρ N S S U K) p) :
    Sound P (W+(n+1)*K) (descend H n p).1 ∧
    (descend H n p).2 ≤ (n+1)*layer ρ N S W K := by
  induction n generalizing j <;> (
    have hn' : _ := Nat.le.intro hn
    have hj := (show j ≤ N by omega)
    have hy := (poly_mono α (Nat.add_le_add_right hn' H)).trans hs
    have hz := (poly_mono β (Nat.add_le_add (Nat.add_le_add_right hn' H) (le_refl _))).trans hw
    have ht (q) (hq : rationalVector q ≤ S) :
        (p.ask q).2 ≤ U+N*perCall ρ N S S U K :=
      (hu q (vec_height (hq.trans (Nat.le_add_right _ _)))).1.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) U))
  case zero =>
      have hs' := (ha.line H).trans hy
      obtain ⟨he,hb'⟩ := line_ok hh p ho (fun q hq => ht q (hq.trans hs'))
      have hm := (hb 1 H _).trans hz
      simp only [descend,Nat.zero_add,one_mul]
      exact ⟨he.mono (by omega),by unfold layer; omega⟩
  case succ =>
    rename_i n ih
    obtain ⟨hv,hc'⟩ := stage_ok ha hb (by omega) hh p ho hy hz ht
    rw [descend]
    dsimp only
    cases he : (stage H p).1 <;> rw [he] at hv
    case done v =>
      refine ⟨Sound.mono hv (Nat.le_add_right _ _),?_⟩
      dsimp only
      rw [Nat.succ_mul]
      unfold layer
      omega
    case lower h =>
      have ht' := compile_limited hc hv.2 hn' hj hk hu
      obtain ⟨hy',hz'⟩ := ih (j:=j+1) (by omega) (hull hv.1 hh) (compile h p)
        (compile_ok h p ho) ht'
      obtain ⟨ha',hb'⟩ := back_ok hc hv.1 hv.2 (Nat.le_of_succ_le hn') hk hy'
      refine ⟨ha',?_⟩
      dsimp only
      rw [Nat.succ_mul]
      unfold layer at hz' ⊢
      omega

end EllipsoidCut.Grid.ShapePanel
