/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.Calibration
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.Penalty

namespace Subtour723.PhaseI
open EncodingSize FixedQuery EllipsoidCut EllipsoidCut.Grid Homogeneous
open scoped Matrix
variable {n m : ℕ}

/-- With no edges, the unique point satisfies the degree equations
exactly when there are no vertices. Charge input, tag and zero value. -/
def trivialCase (n m : ℕ) : Axis.Result m × ℕ :=
  if n = 0 then (.finite 0 0,graphBits n m + 3)
  else (.empty,graphBits n m + 1)

def outputBits : Axis.Result m → ℕ
  | .finite _ z => rational z
  | .empty => 0
  | .ray _ _ => 0

def boundedAnswer : Axis.Result m → Prop
  | .ray _ _ => False
  | _ => True

def Solved (P : Set (Fin m → ℝ)) (c : Vec m) (a : Axis.Result m × ℕ) : Prop :=
  Axis.Correct P c a.1 ∧ boundedAnswer a.1 ∧ outputBits a.1 ≤ a.2

lemma trivial_ok (E : Edges n 0) (c : Vec 0) : Solved (poly E) c (trivialCase n 0) := by
  unfold trivialCase
  split
  next hn =>
    subst n
    refine ⟨⟨⟨?_,?_⟩,?_⟩,trivial,?_⟩
    · refine ⟨fun i => Fin.elim0 i,fun v => Fin.elim0 v,?_⟩
      rintro _ ⟨u,_⟩
      exact Fin.elim0 u
    · intro z _
      simp [dotProduct]
    · simp [dotProduct]
    · change rational 0 ≤ graphBits 0 0 + 3
      decide
  next hn =>
    refine ⟨?_,trivial,Nat.zero_le _⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have h := hz.2.1 ⟨0,Nat.pos_of_ne_zero hn⟩
    simp [total_eq] at h

/-- The six natural constants in r, K and e are fixed once for the
entire family, independent of the graph and objective. -/
def maximize (r : Parameters) (K e : ℕ) (E : Edges n m) (c : Vec m) :
    Axis.Result m × ℕ :=
  if m = 0 then trivialCase n m
  else
    let L := graphBits n m
    let H := major K e (L+1)
    let a := Slack.costVector c H
    let b := Callback.convertPlan r (L+1) (callback E) a
    let w := Slack.initialCost K e L (rationalVector c) H + b.2
    match b.1 with
    | none => (.empty,w+1)
    | some (y,z) =>
      let t := recover y z
      (t.1,w+t.2)

def price (σ : Polynomial ℕ) (K e L C : ℕ) :=
  let H := major K e (L+1)
  let w := σ.eval (L+1+(Slack.exponent C H+3+C))
  L+3 + (Slack.initialCost K e L C H+w+(1+w))

lemma price_rate (σ : Polynomial ℕ) (K e : ℕ) :
    ∃ p : Polynomial ℕ, ∀ L C, price σ K e L C ≤ p.eval (L+C) := by
  let s := fun z : ℕ × ℕ => z.1+z.2
  have hl : Rate s Prod.fst := Rate.small fun _ => Nat.le_add_right _ _
  have hc : Rate s Prod.snd := Rate.small fun _ => Nat.le_add_left _ _
  have a := Rate.const s 1
  have b := Rate.const s 2
  have t := Rate.const s 3
  have f := Rate.const s 4
  have hh := (hl.add a).maj K e
  have h := (hh.add ((b.mul (hc.add hh)).add t)).add b
  have w := ((hl.add a).add ((h.add t).add hc)).eval σ
  have z := ((((((Rate.const s (K+e)).add hl).add hc).add hh).add h).add (Rate.const s 8))
  have init := (((hl.add ((Rate.const s (e+32)).mul (z.pow 2))).add hc).add h).add f
  obtain ⟨p,hp⟩ := (hl.add t).add ((init.add w).add (a.add w))
  exact ⟨p,fun L C => hp (L,C)⟩

lemma positive_ok (E : Edges n m) (hm : 0 < m) {r : Parameters} {K e : ℕ} (σ : Polynomial ℕ)
    {k : ℕ} {v : Fin k → Vec (m+1)}
    (eq : body E = convexHull ℝ (Set.range fun j => realVec (v j)))
    (hw : ∀ j, rationalVector (v j) ≤ major K e (graphBits n m+1)) (c : Vec m)
    (x : Vec (m+1))
    (hopt : let a := Slack.costVector c (major K e (graphBits n m+1))
            let z := Callback.convertPlan r (graphBits n m+1) (callback E) a
            z.1 = some (x,a ⬝ᵥ x) ∧ Optimizes (body E) a (.vertex x) ∧
              z.2 ≤ σ.eval (graphBits n m+1+rationalVector a)) :
    Solved (poly E) c (maximize r K e E c) ∧
      (maximize r K e E c).2 ≤ price σ K e (graphBits n m) (rationalVector c) := by
  obtain ⟨he,ho,hc⟩ := hopt
  have ok := recover_spec E eq hw c ho
  have hl := hc.trans (poly_mono σ (Nat.add_le_add_left (Slack.cost_length c _) _))
  have hout := (Callback.conversion_size he).trans hl
  have hu := recover_cost x (Slack.costVector c (major K e (graphBits n m+1)) ⬝ᵥ x)
  simp only [maximize,if_neg hm.ne',he,price,Solved]
  refine ⟨⟨ok,?_,?_⟩,by omega⟩
  · simp only [recover]
    split <;> exact trivial
  · simp only [recover]
    split <;> simp only [outputBits] <;> omega

lemma zero_ok (r : Parameters) (K e : ℕ) (σ : Polynomial ℕ) (E : Edges n 0) (c : Vec 0) :
    Solved (poly E) c (maximize r K e E c) ∧
    (maximize r K e E c).2 ≤ price σ K e (graphBits n 0) (rationalVector c) := by
  rw [maximize,if_pos rfl]
  refine ⟨trivial_ok E c,?_⟩
  apply le_trans (b:=graphBits n 0 + 3) _ (Nat.le_add_right _ _)
  unfold trivialCase
  split <;> simp

/-- The optimizer takes just the endpoint table and the rational objective. -/
def optimizeMax (E : Edges n m) (c : Vec m) := maximize settings 255 3 E c

theorem uniform_max :
    ∃ p : Polynomial ℕ, ∀ {n m : ℕ} (E : Edges n m) (c : Vec m),
      Solved (poly E) c (optimizeMax E c) ∧
      (optimizeMax E c).2 ≤ p.eval (graphBits n m+rationalVector c) := by
  obtain ⟨σ,hσ⟩ := ellipsoid
  obtain ⟨p,hp⟩ := price_rate σ 255 3
  refine ⟨p,?_⟩
  intro n m E c
  unfold optimizeMax
  by_cases hm : m = 0
  · subst m
    obtain ⟨ok,hc⟩ := zero_ok settings 255 3 σ E c
    exact ⟨ok,hc.trans (hp _ _)⟩
  · have hd := Nat.pos_of_ne_zero hm
    obtain ⟨k,v,hv,hw,_⟩ := vertices E
    have hw' (j) := (hw j).trans (major_mono
      (show m+1 ≤ graphBits n m + 1 by unfold graphBits; omega))
    obtain ⟨x,hx⟩ := hσ E hd (Slack.costVector c (major 255 3 (graphBits n m+1)))
    obtain ⟨ok,hc⟩ := positive_ok (r:=settings) (K:=255) (e:=3) E hd σ hv hw' c x hx
    exact ⟨ok,hc.trans (hp _ _)⟩

end Subtour723.PhaseI
