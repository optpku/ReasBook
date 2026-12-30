/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ClipScan

/-! Optimize separately on the truncated primal set and on its bounded
recession slice. A positive recession optimum supplies the direction. -/
namespace EllipsoidCut.Grid.Truncate
open EncodingSize FixedQuery Homogeneous
open scoped Matrix
variable {n m : ℕ}


structure Settings where
  K : ℕ
  e : ℕ
  primal : Parameters
  a : ℕ
  b : ℕ
  recession : Parameters
  f : ℕ
  g : ℕ

def choose : Axis.Result n → Axis.Result n → Axis.Result n × ℕ
  | .finite x v, .finite d w => combine x d v w
  | _, _ => (.empty,1)

def setup (K e n L H : ℕ) :=
  let width := K+e+n+L+H+8
  L+(e+32)*width^2+2*(n+n)*(n*(n+25)+H+8)+4

def solve (s : Settings) (L : ℕ) (p : Plan n) (c : Vec n) :=
  let H := major s.K s.e L
  let z := reset p
  let a := Slack.solve s.primal s.a s.b L (clip H p) c
  let d := Slack.solve s.recession s.f s.g L (clip 0 z.1) c
  let v := choose a.1 d.1
  (v.1,setup s.K s.e n L H+z.2+a.2+d.2+v.2)

lemma result {r : Parameters} {K e L : ℕ} {p : Plan n} {c : Vec n}
    {P : Set (V n)} (hne : P.Nonempty)
    (h : Axis.Correct P c (Slack.solve r K e L p c).1) :
    ∃ x v, (Slack.solve r K e L p c).1 = .finite x v ∧
       rationalVector x+rational v ≤ (Slack.solve r K e L p c).2 := by
  unfold Slack.solve at h ⊢
  dsimp only at h ⊢
  split at h <;> rename_i he
  · exact False.elim (Set.nonempty_iff_ne_empty.mp hne h)
  · exact ⟨_,_,rfl,by dsimp only; omega⟩

def combineCost (U W : ℕ) := QueryBits.bound (rational 0+W)+2+U+W+U

lemma combine_le {x d : Vec n} {v w : ℚ} {U W : ℕ}
    (hx : rationalVector x+rational v ≤ U) (hd : rationalVector d+rational w ≤ W) :
    (combine x d v w).2 ≤ combineCost U W := by
  have ht := (QueryBits.lt_cost_le 0 w).trans (QueryBits.bound_mono
    (Nat.add_le_add_left (show rational w ≤ W by omega) _))
  simp only [combine,combineCost]
  split <;> dsimp only <;> omega

def price (K e n L B U W : ℕ) :=
  setup K e n L (major K e L)+(2+B*(3*(n*B+B+5)))+U+W+combineCost U W

lemma solve_spec (s : Settings) (L : ℕ) (p : Plan n) (c : Vec n)
    {P : Set (V n)} {B U W : ℕ} (h : Sufficient P (major s.K s.e L)) (hne : P.Nonempty)
    (hz : (reset p).2 ≤ 2+B*(3*(n*B+B+5)))
    (hp : let a := Slack.solve s.primal s.a s.b L (clip (major s.K s.e L) p) c
          Axis.Correct (region P (major s.K s.e L)) c a.1 ∧ a.2 ≤ U)
    (hd : let d := Slack.solve s.recession s.f s.g L (clip 0 (reset p).1) c
          Axis.Correct (region (directions P) 0) c d.1 ∧ d.2 ≤ W) :
    Axis.Correct P c (solve s L p c).1 ∧ (solve s L p c).2 ≤ price s.K s.e n L B U W := by
  obtain ⟨ha,hu⟩ := hp
  obtain ⟨hb,hw⟩ := hd
  obtain ⟨x,v,hx,hv⟩ := result (h.nonempty hne) ha
  obtain ⟨d,w,he,ht⟩ := result (cone_nonempty P) hb
  rw [hx] at ha
  rw [he] at hb
  simp only [solve,hx,he,choose]
  exact ⟨combine_ok h ha hb,Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hz _) hu) hw)
    (combine_le (hv.trans hu) (ht.trans hw))⟩

lemma price_rate {ι : Type*} {L d C : ι → ℕ} (hd : ∀ i, d i ≤ L i) (K e : ℕ)
    (ρ u w : Polynomial ℕ) :
    Rate (fun i => L i+C i) (fun i => price K e (d i) (L i) (ρ.eval (L i))
      (u.eval (L i+C i)) (w.eval (L i+C i))) := by
  let S := fun i => L i+C i
  have n : Rate S d := Rate.small fun i => (hd i).trans (Nat.le_add_right _ _)
  have l : Rate S L := Rate.small fun _ => Nat.le_add_right _ _
  have h : Rate S S := Rate.small fun _ => le_rfl
  have H := l.maj K e
  have B := l.eval ρ
  have U := h.eval u
  have W := h.eval w
  have a := Rate.const S 2
  have b := Rate.const S 8
  have width := ((((Rate.const S (K+e)).add n).add l).add H).add b
  have rows := (((a.mul (n.add n)).mul (((n.mul (n.add (Rate.const S 25))).add H).add b)))
  have init := ((l.add ((Rate.const S (e+32)).mul (width.pow 2))).add rows).add (Rate.const S 4)
  have r := a.add (B.mul ((Rate.const S 3).mul (((n.mul B).add B).add (Rate.const S 5))))
  have cmp := (((((Rate.const S (rational 0)).add W).bits.add a).add U).add W).add U
  exact (((init.add r).add U).add W).add cmp

end EllipsoidCut.Grid.Truncate
