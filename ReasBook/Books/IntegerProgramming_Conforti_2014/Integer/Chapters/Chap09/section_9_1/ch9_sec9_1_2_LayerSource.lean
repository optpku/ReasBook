/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerBill

/-! A source is a position in the actual residual queue together with
a vector in that position's dimension. Replaying the path is part of
the statement, rather than choosing an inverse of a set image. -/
namespace FlatnessBits.LayerSource
open BranchTape BranchSearch LiftPath LayerSlices
open FrontierFinish (region)
variable {n k : ℕ}

abbrev Source (rs : Queue k) := (i : Fin rs.length) × (Fin (rs.get i).s.n → ℤ)

def emits (rs : Queue k) (z : Fin k → ℤ) (q : Source rs) :=
  let r := rs.get q.1
  q.2 ∈ points r.s.A r.s.b ∧ r.path.apply q.2 = z

theorem exists_iff (rs : Queue k) (z : Fin k → ℤ) :
    (∃ q, emits rs z q) ↔ z ∈ region rs := by
  constructor
  · rintro ⟨⟨i,x⟩,hx,hz⟩
    exact Set.mem_iUnion₂.mpr ⟨_,rs.get_mem i,x,hx,hz⟩
  · intro h
    obtain ⟨r,hr,hrz⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    obtain ⟨x,hx,hz⟩ := hrz
    exact ⟨⟨i,x⟩,hx,hz⟩

theorem unique (rs : Queue k) (hd : rs.Pairwise fun x y ↦ Disjoint x.image y.image)
    (hi : ∀ r ∈ rs, Function.Injective r.path.apply) (z : Fin k → ℤ) :
    z ∈ region rs ↔ ∃! q, emits rs z q := by
  rw [← exists_iff]
  refine ⟨?_,fun h ↦ h.exists⟩
  rintro ⟨⟨i,x⟩,hx,hz⟩
  refine ⟨⟨i,x⟩,⟨hx,hz⟩,?_⟩
  rintro ⟨j,y⟩ ⟨hy,he⟩
  have hu : z ∈ (rs.get i).image := ⟨x,hx,hz⟩
  have hv : z ∈ (rs.get j).image := ⟨y,hy,he⟩
  have hij : i = j := by
    by_contra h
    have hh := List.pairwise_iff_get.mp hd
    rcases Fin.lt_or_lt_of_ne h with hl | hl
    · exact Set.disjoint_left.mp (hh i j hl) hu hv
    · exact Set.disjoint_left.mp (hh j i hl) hv hu
  subst j
  have hyx : y = x := hi _ (rs.get_mem i) (he.trans hz.symm)
  subst y
  rfl

def replay (rs : Queue k) (z : Fin k → ℤ) (q : Source rs) :=
  let r := rs.get q.1
  q.2 ∈ points r.s.A r.s.b ∧
    ∃ w, r.path.replay q.2 = some w ∧ w.point = z ∧
      w.trace.length + r.s.n = k ∧
      w.ticks ≤ (Binary.pathPolynomial k).eval (r.path.size + EncodingSize.integerVector q.2)

theorem replay_iff (rs : Queue k) (z : Fin k → ℤ) (q : Source rs) :
    replay rs z q ↔ emits rs z q := by
  obtain ⟨w,hw,he,hl,hb⟩ := (rs.get q.1).path.measured q.2
  constructor
  · rintro ⟨hm,v,hv,hz,_⟩
    have h : v = w := Option.some.inj (hv.symm.trans hw)
    subst v
    exact ⟨hm,he.symm.trans hz⟩
  · rintro ⟨hm,hz⟩
    exact ⟨hm,w,hw,he.trans hz,hl,hb⟩

theorem complete (rs : Queue k) (hd : rs.Pairwise fun x y ↦ Disjoint x.image y.image)
    (hi : ∀ r ∈ rs, Function.Injective r.path.apply) (z : Fin k → ℤ) :
    z ∈ region rs ↔ ∃! q, replay rs z q := by
  simp only [replay_iff]
  exact unique rs hd hi z

end FlatnessBits.LayerSource
