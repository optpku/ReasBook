/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerReturn

/-! Direction exit in the actual search driver. The saved path contributes
at most one copy per integer layer, independently of the unseen suffix. -/
namespace FlatnessBits.LayerReturn
open BranchTape LiftPath BranchSearch Polynomial
open ResidualStorage (factor encode)
open FrontierFinish (amount region)
open LayerSlices (range cost distinct)
open LayerFeed (driver)
variable {k n m : ℕ}

theorem length (p : LiftPath.Path (n + 1) k) (rs : Queue (n + 1)) {v : ℕ}
    (h : rs.length ≤ ProjectedLayers.cap n) (hv : storage rs ≤ v) :
    (encode (rs.map (PathJoin.attach p))).length ≤
      factor k * (ProjectedLayers.cap n*p.size+v) := by
  refine (ResidualStorage.length _).trans (Nat.mul_le_mul_left _ ?_)
  rw [storage,PathJoin.amount,List.length_map,Nat.add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h) hv

/-- At the exit of this branch the machine has either recovered an
integer point or written the whole strictly lower-dimensional queue.
The partition is asserted in the current coordinates, before applying
the arbitrary incoming path. -/
theorem certified (n k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (p : LiftPath.Path (n + 1) k) (tail : Bits),
    IsCompact (rational_matrix_polyhedron A b) →
    ∀ d : FlatDirectionCertificate (rational_matrix_polyhedron A b),
    let s : SystemReader.Input := ⟨m,n + 1,A,b⟩
    let js := range A b d.1
    ∃ rs y t, @ReturnControl.direction driver k s (ResidualPath.encode p ++ tail)
        ⟨p,tail,rfl⟩ (vector d.1) = some (y,t) ∧
      LayerImages.ready rs ∧ distinct rs ∧ region rs = points A b ∧
      rs.length ≤ js.length ∧ js.length ≤ ProjectedLayers.cap n ∧
      region (rs.map (PathJoin.attach p)) = p.apply '' points A b ∧
      Result n (rs.map (PathJoin.attach p)) y ∧
      (vector d.1).length + cost (coefficientGcd d.1).natAbs js + (QueueReturn.wire y).length < t ∧
      t + (QueueReturn.wire y).length ≤ f.eval (AttachedFrontier.input A b p d.1) := by
  obtain ⟨q,hq⟩ := LayerSlices.certified n
  obtain ⟨r,hr⟩ := ReturnBound.polynomial k
  let l := C (factor k) * (C (ProjectedLayers.cap n)*X + q)
  refine ⟨2*(4*X+2+q+(32*l+17+r.comp l)),?_⟩
  intro m A b p tail hp d s js
  obtain ⟨rs,w,hw,hs,hd,he,hl,hcap,hg,hb⟩ := hq A b hp d
  have hn : rs.length ≤ js.length := hl.trans (List.length_filter_le _ _)
  obtain ⟨y,t,ht,hy,hlo,hup⟩ := direction s p tail d.1 rs w hw hs
  refine ⟨rs,y,t,ht,hs,hd,he,hn,hcap,?_,hy,?_,?_⟩
  · rw [PathJoin.region,he]
  · change _ + cost _ js ≤ w at hg
    omega
  · let v := AttachedFrontier.input A b p d.1
    have hv : ProjectionPolynomial.size A b d.1 ≤ v := Nat.le_add_right _ _
    have hv' : p.size ≤ v := Nat.le_add_left _ _
    have hqv := hb.trans (evalMono q hv)
    have hlv : (encode (rs.map (PathJoin.attach p))).length ≤ l.eval v := by
      rw [show l.eval v = factor k*(ProjectedLayers.cap n*v+q.eval v) by
        simp only [l,eval_mul,eval_C,eval_X,eval_add]]
      have h := length p rs (hn.trans hcap) (v := q.eval v) (by unfold storage; omega)
      exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ hv') _))
    have hrate := ReturnBound.mono k hlv
    rw [← hr (l.eval v)] at hrate
    have hi : (vector d.1).length ≤ 2*v := by
      rw [DirectionBits.length]
      unfold ProjectionPolynomial.size at hv
      omega
    change _ ≤ Polynomial.eval v _
    simp only [eval_mul,eval_ofNat,eval_add,eval_X,eval_comp]
    omega

end FlatnessBits.LayerReturn
