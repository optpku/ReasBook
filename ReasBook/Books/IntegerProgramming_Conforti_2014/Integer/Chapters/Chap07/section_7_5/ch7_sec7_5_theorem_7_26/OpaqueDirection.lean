/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.OpaquePenalty

/-! A bounded-section optimization gives the maximum directional gain
and an attaining vector. The anchor is supplied by the primal stage. -/
namespace EllipsoidCut.Grid.Opaque
open EncodingSize FixedQuery Homogeneous Truncate
open scoped Matrix
variable {n m : ℕ}

structure Direction where
  r : Parameters
  K : ℕ
  e : ℕ
  a : ℕ
  b : ℕ

def directionCost (a b L : ℕ) := L+(b+32)*(a+b+L+major a b L+8)^2+4

def direction (s : Direction) (L : ℕ) (p : Source n) (x c : Vec n) : Option (Vec n × ℚ) × ℕ :=
  let H := major s.K s.e (L+1)
  let f := wrap 0 (liftCode p (major s.a s.b L) x)
  let z := Callback.convertPlan s.r (L+1) f (Slack.costVector c H)
  let w := directionCost s.a s.b L+Slack.initialCost s.K s.e L (rationalVector c) H+z.2
  match z.1 with
  | some (v,y) => (some (tail v,y),w+1+rationalVector (tail v)+rational y)
  | none => (none,w+1)

def directionBound (s : Direction) (σ : Polynomial ℕ) (L C : ℕ) :=
  let H := major s.K s.e (L+1)
  let w := σ.eval (L+1+(Slack.exponent C H+3+C))
  directionCost s.a s.b L+Slack.initialCost s.K s.e L C H+w+1+w

lemma direction_rate {ι : Type*} {L C : ι → ℕ} (s : Direction) (σ : Polynomial ℕ) :
    Rate (fun i => L i+C i) (fun i => directionBound s σ (L i) (C i)) := by
  let S := fun i => L i+C i
  have l : Rate S L := Rate.small fun _ => Nat.le_add_right _ _
  have c : Rate S C := Rate.small fun _ => Nat.le_add_left _ _
  have a := Rate.const S 1
  have b := Rate.const S 2
  have t := Rate.const S 3
  have f := Rate.const S 4
  have j := Rate.const S 8
  have m := (((Rate.const S (s.a+s.b)).add l).add (l.maj s.a s.b)).add j
  have u := (l.add ((Rate.const S (s.b+32)).mul (m.pow 2))).add f
  have h := (l.add a).maj s.K s.e
  have e := (h.add ((b.mul (c.add h)).add t)).add b
  have w := ((l.add a).add ((e.add t).add c)).eval σ
  have z := (((((Rate.const S (s.K+s.e)).add l).add c).add h).add e).add j
  have init := (((l.add ((Rate.const S (s.e+32)).mul (z.pow 2))).add c).add e).add f
  exact (((u.add init).add w).add a).add w

lemma direction_spec (s : Direction) (σ : Polynomial ℕ) (L : ℕ) (p : Source n) (x c : Vec n)
    {P : Set (V n)} {k : ℕ} {v : Fin k → Vec (n+1)}
    (eq : sectionP P = convexHull ℝ (Set.range fun j => realVec (v j)))
    (hw : ∀ j, rationalVector (v j) ≤ major s.K s.e (L+1))
    (h : let y := Slack.costVector c (major s.K s.e (L+1))
         let z := Callback.convertPlan s.r (L+1) (wrap 0 (liftCode p (major s.a s.b L) x)) y
         ∃ u, z.1 = some (u,y ⬝ᵥ u) ∧ Optimizes (sectionP P) y (.vertex u) ∧
           z.2 ≤ σ.eval (L+1+rationalVector y)) :
    ∃ d w, (direction s L p x c).1 = some (d,w) ∧
      Axis.Correct (Truncate.region (directions P) 0) c (.finite d w) ∧
      rationalVector d+rational w ≤ (direction s L p x c).2 ∧
      (direction s L p x c).2 ≤ directionBound s σ L (rationalVector c) := by
  obtain ⟨u,he,ho,hc⟩ := h
  have ht := hc.trans (poly_mono σ (Nat.add_le_add_left (Slack.cost_length c _) _))
  have hv := (Nat.add_le_add_right (tail_bits u) _).trans ((Callback.conversion_size he).trans ht)
  have ok := penalty eq hw c ho
  simp only [direction,directionBound,he]
  exact ⟨_,_,rfl,ok,by omega,by omega⟩

theorem uniform_direction {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (p : ∀ i, Source (dim i))
    (ok : ∀ i q, Separates (P i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (len i+rationalVector q))
    (x : ∀ i, Vec (dim i)) (hx : ∀ i, realVec (x i) ∈ P i)
    (hX : Rate len (fun i => rationalVector (x i))) :
    ∃ s : Direction, ∃ τ : Polynomial ℕ, ∀ i, 0 < dim i → (interior (P i)).Nonempty →
      ∀ c : Vec (dim i), ∃ d w, (direction s (len i) (p i) (x i) c).1 = some (d,w) ∧
        Axis.Correct (Truncate.region (directions (P i)) 0) c (.finite d w) ∧
        rationalVector d+rational w ≤ (direction s (len i) (p i) (x i) c).2 ∧
        (direction s (len i) (p i) (x i) c).2 ≤ τ.eval (len i+rationalVector c) := by
  obtain ⟨a,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  let A := a.eval 1
  let b := a.natDegree
  let L := fun i => len i+1
  let f := fun i => liftCode (p i) (major A b (len i)) (x i)
  have hd (i) := (ha i).1
  have hl : Rate len len := Rate.small fun _ => le_rfl
  obtain ⟨ρ,hρ⟩ := lift_rate hd (hl.maj A b) p π speed x hX
  obtain ⟨u,hu⟩ := wrap_rate (fun i => Nat.succ_le_succ (hd i)) (Rate.const L 0) f ρ hρ
  have ht := Truncate.region_family (cone_family h (fun i => ⟨_,hx i⟩)) (Rate.const L 0)
  have hs (i) (q) : Separates (sectionP (P i)) q (Callback.oracle (wrap 0 (f i)) q) := by
    obtain ⟨_,m,M,g,e,hM,hg⟩ := ha i
    rw [e]
    exact section_ok (fun j l => (hM j l).trans (major_le a _))
      (fun j => (hg j).trans (major_le a _)) (p i) (e ▸ ok i) (e ▸ hx i) q
  obtain ⟨r,σ,hσ⟩ := Callback.coded_optimization ht (fun i => wrap 0 (f i)) hs u hu
  obtain ⟨v,hv⟩ := family_generators ht
  let s : Direction := ⟨r,v.eval 1,v.natDegree,A,b⟩
  obtain ⟨τ,hτ⟩ := direction_rate (ι:=Σ i, Vec (dim i)) (L:=fun z => len z.1)
    (C:=fun z => rationalVector z.2) s σ
  refine ⟨s,τ,fun i hn hi c => ?_⟩
  obtain ⟨k,y,eq,hw,_⟩ := hv i (Truncate.bounded _ _)
  obtain ⟨d,w,he,hc,hb,hd⟩ := direction_spec s σ (len i) (p i) (x i) c eq
    (fun j => (hw j).trans (major_le v _))
    (hσ i (Nat.succ_lt_succ hn) (Truncate.bounded _ _) (section_full hi) _)
  exact ⟨d,w,he,hc,hb,hd.trans (hτ ⟨i,c⟩)⟩

end EllipsoidCut.Grid.Opaque
