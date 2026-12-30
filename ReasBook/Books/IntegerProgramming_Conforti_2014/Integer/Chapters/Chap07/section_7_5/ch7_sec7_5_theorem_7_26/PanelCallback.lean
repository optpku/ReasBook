/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PanelSubstitute

/-! The same original call is made at a lifted point and its actual
reply is transformed back. The work allowance grows by one local
arithmetic bill per coordinate, regardless of the oracle's polynomial. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery Opaque Eliminate
variable {n S T R U K N j : ℕ}

def Limited (T R U : ℕ) (p : Source n) :=
  ∀ q, Height T q 0 → (p.ask q).2 ≤ U ∧
    ∀ a b, (p.ask q).1 = .cut a b → Height R a b

def Arithmetic (ρ : Polynomial ℕ) :=
  ∀ n s q, extendCost n s q + rowCost n s q + 3 ≤ ρ.eval (n+s+q)

lemma arithmetic : ∃ ρ, Arithmetic ρ := by
  let I := ℕ × ℕ × ℕ
  let L := fun i : I => i.1+i.2.1+i.2.2
  have x : Rate L (fun i => i.1) := Rate.small fun i => by unfold L; omega
  have y : Rate L (fun i => i.2.1) := Rate.small fun i => by unfold L; omega
  have z : Rate L (fun i => i.2.2) := Rate.small fun i => by unfold L; omega
  obtain ⟨p,hp⟩ := ((extend_rate x y z).add (row_rate x y z)).add (Rate.const L 3)
  exact ⟨p,fun n s q => hp (n,s,q)⟩

def perCall (ρ : Polynomial ℕ) (N S T R K : ℕ) :=
  let x := T+N*K
  let y := R+N*K
  ρ.eval (N+S+N*unitsCost x) + 3 + ρ.eval (N+S+(N*unitsCost y+unitsCost y))

lemma growth_mono (hn : n ≤ N) (s : ℕ) : growth n s ≤ growth N s := by
  unfold growth coeffBits
  gcongr

lemma compile_limited {p : Source (n+1)} {ρ : Polynomial ℕ} (ha : Arithmetic ρ)
    {h : Chart n} (hs : size h ≤ S) (hn : n+1 ≤ N) (hj : j ≤ N)
    (hk : growth N S ≤ K)
    (hp : Limited (T+(n+1)*K) (R+j*K) (U+j*perCall ρ N S T R K) p) :
    Limited (T+n*K) (R+(j+1)*K) (U+(j+1)*perCall ρ N S T R K) (compile h p) := by
  intro q hq
  have ht := (growth_mono (Nat.le_of_succ_le hn) S).trans hk
  have hl := (extend_height h hs hq).mono (u:=T+(n+1)*K) (by rw [Nat.succ_mul]; omega)
  obtain ⟨hc,hr⟩ := hp _ hl
  have hw := (hq.mono (Nat.add_le_add_left (Nat.mul_le_mul_right K (Nat.le_of_succ_le hn)) T)).bits.1
  have he : (extend h q).2 ≤ ρ.eval (N+S+N*unitsCost (T+N*K)) := by
    refine (extend_le h q).2.trans (le_trans ?_ ((ha n (size h) (rationalVector q)).trans
      (poly_mono ρ ?_)))
    · omega
    · exact Nat.add_le_add (Nat.add_le_add (Nat.le_of_succ_le hn) hs)
        (hw.trans (Nat.mul_le_mul_right _ (Nat.le_of_succ_le hn)))
  simp only [compile,Eliminate.call,Nat.succ_mul j,perCall] at hc ⊢
  cases e : (p.ask (extend h q).1).1
  case cut a b =>
    have hg := hr a b e
    have hh := (row_height_step h hs hg).mono (u:=R+(j*K+K)) (by omega)
    have hb := (hg.mono (Nat.add_le_add_left (Nat.mul_le_mul_right K hj) R)).bits
    have hv := Nat.add_le_add (hb.1.trans (Nat.mul_le_mul_right _ hn)) hb.2
    have hy := (row_le h hv).trans (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ 3)
      ((ha n (size h) _).trans (poly_mono ρ
        (Nat.add_le_add_right (Nat.add_le_add (Nat.le_of_succ_le hn) hs) _)))))
    refine ⟨by dsimp only; omega,?_⟩
    intro a' b' e'
    cases e'
    exact hh
  all_goals exact ⟨by dsimp only; omega,fun _ _ e' => by contradiction⟩

end EllipsoidCut.Grid.ShapePanel
