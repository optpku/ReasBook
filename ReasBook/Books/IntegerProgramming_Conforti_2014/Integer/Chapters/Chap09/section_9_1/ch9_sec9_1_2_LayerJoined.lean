/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerRecovery

/-! Attaching the previous substitutions preserves the chosen current
source. Even if the external path is not injective, the point is indexed
in the current coordinates. Charge one replay after the branch exit. -/
namespace FlatnessBits.LayerJoined
open BranchTape LiftPath LayerSource LayerReplay BranchSearch Polynomial
open FrontierFinish (region amount)
variable {n k : ℕ}

def recovers (rs : Queue n) (p : LiftPath.Path n k) (t bound : ℕ)
    (z : Fin n → ℤ) (q : Source rs) :=
  emits rs z q ∧
    ∃ v, executed (PathJoin.attach p (rs.get q.1)) q.2 (p.apply z) v ∧
      (TapeReplay.encode (some (p.apply z))).length < v ∧
      t + v + EncodingSize.integerVector (p.apply z) + (vector q.2).length ≤ bound

theorem propagate (k : ℕ) : ∃ g : Polynomial ℕ, ∀ {n : ℕ} (rs : Queue n)
    (p : LiftPath.Path n k), (∀ r ∈ rs, r.ready) →
    ∀ t b, p.size + amount rs ≤ b → ∀ z q,
      recovers rs p t (t + g.eval b) z q ↔ emits rs z q := by
  obtain ⟨g,hg⟩ := measured k
  refine ⟨g,?_⟩
  intro n rs p hr t b hb z q
  refine ⟨And.left,fun h ↦ ⟨h,?_⟩⟩
  let r := rs.get q.1
  let s := PathJoin.attach p r
  have hm : r ∈ rs := rs.get_mem q.1
  have hs : s.costSize ≤ b := by
    have hl : s.costSize = p.size+r.costSize := by
      simp only [s,PathJoin.attach,Residual.costSize,LiftPath.Path.join_size,Nat.add_assoc]
    rw [hl]
    exact (Nat.add_le_add_left (member rs r hm) _).trans hb
  have he : s.path.apply q.2 = p.apply z := by
    have hx : r.path.apply q.2 = z := h.2
    exact (p.join_apply r.path q.2).trans (congrArg p.apply hx)
  obtain ⟨v,hv,hl,hu⟩ := hg s (hr _ hm) q.2 h.1
  rw [he] at hv hl hu
  refine ⟨v,hv,hl,?_⟩
  rw [Nat.add_assoc (t+v),Nat.add_assoc t]
  apply Nat.add_le_add_left
  rw [← Nat.add_assoc]
  exact hu.trans (evalMono g hs)

open LayerFeed (driver)
theorem certified (n k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (p : LiftPath.Path (n + 1) k) (tail : Bits),
    IsCompact (rational_matrix_polyhedron A b) →
    ∀ d : FlatDirectionCertificate (rational_matrix_polyhedron A b),
    let s : SystemReader.Input := ⟨m,n+1,A,b⟩
    let bound := f.eval (AttachedFrontier.input A b p d.1)
    ∃ rs w y t, @ReturnControl.expand driver s d.1 = some (rs,w) ∧
      LayerBill.bill A b d.1 rs w ∧
      @ReturnControl.direction driver k s (ResidualPath.encode p ++ tail)
        ⟨p,tail,rfl⟩ (vector d.1) = some (y,t) ∧
      LayerReturn.Result n (rs.map (PathJoin.attach p)) y ∧
      region (rs.map (PathJoin.attach p)) = p.apply '' points A b ∧
      w + (QueueReturn.wire y).length < t ∧ t + (QueueReturn.wire y).length ≤ bound ∧
      ∀ z, z ∈ points A b ↔ ∃! q, recovers rs p t bound z q := by
  obtain ⟨a,ha⟩ := LayerSlices.certified n
  obtain ⟨b',hb⟩ := LayerReturn.certified n k
  obtain ⟨g,hg⟩ := propagate k
  refine ⟨b' + g.comp (X+a),?_⟩
  intro m A b p tail hp d s bound
  let v := AttachedFrontier.input A b p d.1
  obtain ⟨rs,w,hw,hr,hd,he,_,_,_,hu⟩ := ha A b hp d
  have bill := LayerBill.complete A b d.1 hp d.2.1 hw
  have hi := LayerBill.injective A b d.1 bill
  obtain ⟨y,t,ht,hy,hl,_⟩ := LayerReturn.direction s p tail d.1 rs w hw hr
  obtain ⟨_,y',t',ht',_,_,_,_,_,_,_,_,hb'⟩ := hb A b p tail hp d
  have heq := Option.some.inj (ht.symm.trans ht')
  cases heq
  have hlim : bound = b'.eval v + g.eval (v+a.eval v) := by
    simp only [bound,v,eval_add,eval_comp,eval_X]
  have hv : ProjectionPolynomial.size A b d.1 ≤ v := Nat.le_add_right _ _
  have hpv : p.size ≤ v := Nat.le_add_left _ _
  have hs : p.size + amount rs ≤ v+a.eval v := by
    have := hu.trans (evalMono a hv)
    omega
  change t + (QueueReturn.wire y).length ≤ b'.eval v at hb'
  refine ⟨rs,w,y,t,hw,bill,ht,hy,?_,by omega,by omega,fun z ↦ ?_⟩
  · rw [PathJoin.region,he]
  rw [← he,LayerSource.unique rs hd hi]
  have hiff (q : Source rs) : recovers rs p t bound z q ↔ emits rs z q := by
    refine ⟨And.left,fun e ↦ ?_⟩
    obtain ⟨_,u,hx,hw',hz⟩ := (hg rs p (fun r h ↦ (hr r h).1) t _ hs z q).2 e
    exact ⟨e,u,hx,hw',by omega⟩
  simp only [hiff]

end FlatnessBits.LayerJoined
