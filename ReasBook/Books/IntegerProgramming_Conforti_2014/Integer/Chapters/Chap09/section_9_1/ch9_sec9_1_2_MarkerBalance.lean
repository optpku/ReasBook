/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerFront

namespace FlatnessBits.MarkerBalance
open SystemReader

def plus (u : ℕ) (z : Bits × ℕ) := (z.1,z.2+u)

theorem second (s : Input) {k : ℕ} (hk : s.n ≤ k) (mode : Bool) :
    MarkerEllipsoid.onTape k mode s.encode ⟨s,rfl,hk⟩ =
      (SwapEllipsoid.onTape mode s.encode ⟨s,rfl⟩).map (plus (MarkerHeader.overhead s)) := by
  rw [MarkerEllipsoid.onTape,SwapEllipsoid.onTape,DirectHeader.decoded s k hk,
    (FieldSystem.certified s).1]
  dsimp only
  split
  · rename_i h
    let D : Columns.Shape s.m := h ▸ s.A
    cases mode
    · simp only [Bool.false_eq_true,if_false]
      cases SwapEllipsoid.displacement D s.b <;>
        simp [plus,MarkerHeader.cost,add_right_comm (FieldSystem.ticks s) (MarkerHeader.overhead s)]
    · simp only [if_true]
      cases SwapEllipsoid.image D s.b <;>
        simp [plus,MarkerHeader.cost,add_right_comm (FieldSystem.ticks s) (MarkerHeader.overhead s)]
  · rfl

theorem first (s : Input) {k : ℕ} (hk : s.n ≤ k)
    {a : Option (Bits × ℕ)} {t : ℕ} (e : FieldFront.read s.encode ⟨s,rfl⟩ = some (a,t)) :
    MarkerFront.read k s.encode ⟨s,rfl,hk⟩ = some (a,t+MarkerHeader.overhead s) := by
  rw [FieldFront.equal] at e
  obtain ⟨u,hu,hb⟩ := FieldFront.shifted s _ (MarkerHeader.cost s) e
  unfold MarkerHeader.cost at hb
  rw [MarkerFront.equal s k hk,hu,show u = t+MarkerHeader.overhead s by omega]

theorem both (s : Input) {k : ℕ} (hk : s.n ≤ k) {y : Bits} {c t : ℕ}
    (e : FieldFront.read s.encode ⟨s,rfl⟩ = some (some (y,c),t)) :
    ∃ b : Input, y = b.encode ∧ b.n ≤ k ∧
      MarkerFront.run k s.encode ⟨s,rfl,hk⟩ =
        (FieldFront.run s.encode ⟨s,rfl⟩).map
          (plus (MarkerHeader.overhead s + MarkerHeader.overhead b)) := by
  have f := first s hk e
  obtain ⟨b,rfl,hb⟩ := MarkerFront.ready k _ _ _ _ _ f
  refine ⟨b,rfl,hb,?_⟩
  rw [MarkerFront.again _ f ⟨b,rfl,hb⟩,FieldFront.again _ e ⟨b,rfl⟩,second b hb]
  cases SwapEllipsoid.onTape false b.encode ⟨b,rfl⟩ with
  | none => rfl
  | some z =>
    obtain ⟨zs,j⟩ := z
    simp only [Option.map_some,plus,Option.some.injEq,Prod.mk.injEq,true_and]
    omega

theorem success (s : Input) {k : ℕ} (hk : s.n ≤ k) {ys : Bits} {u : ℕ}
    (h : FieldFront.run s.encode ⟨s,rfl⟩ = some (ys,u)) :
    ∃ (b : Input) (c t : ℕ), FieldFront.read s.encode ⟨s,rfl⟩ = some (some (b.encode,c),t) ∧
      b.n ≤ k ∧ b.encode.length ≤ u ∧
      MarkerFront.run k s.encode ⟨s,rfl,hk⟩ =
        some (ys,u + (MarkerHeader.overhead s + MarkerHeader.overhead b)) ∧
      MarkerHeader.overhead s + MarkerHeader.overhead b ≤ 18*(s.encode.length+u)+22 := by
  have hstep : ∃ y c t, FieldFront.read s.encode ⟨s,rfl⟩ = some (some (y,c),t) := by
    suffices ∀ r (g : SwapFlatness.Ready r), SwapFlatness.complete r g = some (ys,u) →
      ∃ y c t, r = some (some (y,c),t) from this _ _ h
    rintro (_ | ⟨(_ | ⟨y,c⟩),t⟩) g e
    · contradiction
    · contradiction
    · exact ⟨_,_,_,rfl⟩
  obtain ⟨y,c,t,e⟩ := hstep
  obtain ⟨b,rfl,hb,hv⟩ := both s hk e
  rw [h] at hv
  have hl : b.encode.length ≤ u := by
    rw [FieldFront.again _ e ⟨b,rfl⟩] at h
    cases hq : SwapEllipsoid.onTape false b.encode ⟨b,rfl⟩ <;> rw [hq] at h
    case none => contradiction
    case some z =>
      obtain ⟨zs,j⟩ := z
      simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      omega
  refine ⟨b,c,t,e,hb,hl,hv,?_⟩
  have := MarkerHeader.overhead_bound s
  have := MarkerHeader.overhead_bound b
  omega
end FlatnessBits.MarkerBalance
