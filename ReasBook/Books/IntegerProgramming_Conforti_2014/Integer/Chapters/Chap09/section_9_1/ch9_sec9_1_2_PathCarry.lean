/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PackedLeaf

/-! Push the retained path of the current residual into each newly
written child. The executable writer gets the unchanged parent stack,
not a typed path to traverse or a precomputed list of attached records. -/
namespace FlatnessBits.PathCarry
open LiftPath BranchTape ResidualStorage Retained Polynomial QueueBuild
variable {k n m : ℕ}

theorem join (p : LiftPath.Path m n) (q : LiftPath.Path k m) :
    ResidualPath.encode (p.join q) = ResidualPath.encode p ++ ResidualPath.encode q := by
  induction p with
  | stop => rfl
  | step D o r ih =>
    simp only [Path.join,ResidualPath.encode,ih,List.append_assoc]

def initial (r : Residual k) (stack : Raw r) :=
  PathSlice.read r.s.n k stack.val (by
    obtain ⟨tail,ht⟩ := stack.property
    exact ⟨r.path,tail,ht⟩)

theorem copied (r : Residual k) (stack : Raw r) :
    initial r stack = (ResidualPath.encode r.path,1+4*r.path.size) := by
  obtain ⟨xs,tail,rfl⟩ := stack
  exact PathSlice.exact r.path tail _

theorem copy_cost (r : Residual k) (stack : Raw r) :
    Writes (initial r stack) (ResidualPath.encode r.path) (1+2*X) := by
  refine ⟨_,copied r stack,?_⟩
  rw [eval_add,eval_one,eval_mul,eval_ofNat,eval_X,ResidualPath.length]
  omega

def item (r : Residual k) (stack : Raw r) (s : Residual r.s.n) :=
  let path := WireWriter.join (initial r stack) (WireWriter.path s.path)
  WireWriter.join (WireWriter.join (WireWriter.systemWord s.s) path)
    (WireWriter.ellipsoid s.ellipsoid)

noncomputable def itemBound : Polynomial ℕ :=
  pair (pair QueueSystem.budget (pair (1+2*X) (limit SignedOutput.bound))) (4*X)

theorem item_spec (r : Residual k) (stack : Raw r) (s : Residual r.s.n) :
    Writes (item r stack s) (record (PathJoin.attach r.path s)) itemBound := by
  simp only [item,WireWriter.join_eq,WireWriter.path_eq,WireWriter.system_eq,
    WireWriter.ellipsoid_eq,record,PathJoin.attach,join]
  exact combine (combine (QueueOutput.system_spec _) (combine (copy_cost r stack)
    (QueuePathWriter.certified _))) (QueueOutput.field_bound _)

def emit (r : Residual k) (stack : Raw r) (rs : Queue r.s.n) :=
  WireWriter.collect (item r stack) rs

theorem written (r : Residual k) (stack : Raw r) (rs : Queue r.s.n) :
    Writes (emit r stack rs) (encode (rs.map (PathJoin.attach r.path))) (limit itemBound) := by
  rw [emit,WireWriter.collect_eq,encode,List.flatMap_map]
  apply writes _ _ (item_spec r stack)
  intro s h
  apply nonempty (PathJoin.attach r.path s) []
  rw [List.append_nil];exact h

theorem same (r : Residual k) (a b : Raw r) (rs : Queue r.s.n) : emit r a rs = emit r b rs := by
  have h : item r a = item r b := by
    funext s
    simp only [item,copied]
  rw [emit,emit,h]

end FlatnessBits.PathCarry

namespace FlatnessBits.PathCarry
open LiftPath BranchTape ResidualStorage Retained Polynomial QueueBuild
variable {k : ℕ}

def batch (r : Residual k) (stack : Raw r) (rs : Queue r.s.n) : Option (Sum Bits Bits × ℕ) :=
  let a := emit r stack rs
  (PackedLeaf.scan k a.1 (by
    obtain ⟨t,ht,_⟩ := written r stack rs
    exact ⟨_,congrArg Prod.fst ht⟩)).map fun b ↦ (PackedLeaf.package a.1 b.1,a.2+b.2)

theorem batch_same (r : Residual k) (a b : Raw r) (rs : Queue r.s.n) :
    batch r a rs = batch r b rs := by
  have go : ∀ u v : Bits × ℕ, u = v → ∀ (hu : PackedLeaf.Valid k u.1) (hv : PackedLeaf.Valid k v.1),
      ((PackedLeaf.scan k u.1 hu).map fun w ↦ (PackedLeaf.package u.1 w.1,u.2+w.2)) =
      ((PackedLeaf.scan k v.1 hv).map fun w ↦ (PackedLeaf.package v.1 w.1,v.2+w.2)) := by
    intro u v e;subst v;intros;rfl
  exact go _ _ (same r a b rs) _ _

noncomputable def budget (k : ℕ) : Polynomial ℕ :=
  (limit itemBound).comp (C (factor k)*X) + (C (24*factor k)*X+3) + PackedPoint.limit k

theorem certified (r : Residual k) (stack : Raw r) (rs : Queue r.s.n) :
    let ts := rs.map (PathJoin.attach r.path)
    ∃ z u t, FrontierFinish.run ts = some (z,u) ∧ batch r stack rs = some (PackedLeaf.result ts z,t) ∧
      PackedLeaf.short z t ∧ t ≤ (budget k).eval (storage ts) := by
  intro ts
  obtain ⟨z,u,t,hu,ht,hs,hb⟩ := PackedLeaf.scan_cost ts ⟨ts,rfl⟩
  obtain ⟨v,hv,bv⟩ := written r stack rs
  refine ⟨z,u,v+t,hu,?_,fun x e ↦ (hs x e).trans_le (Nat.le_add_left _ _),?_⟩
  · have go : ∀ a : Bits × ℕ, a = (encode ts,v) → ∀ ha : PackedLeaf.Valid k a.1,
        ((PackedLeaf.scan k a.1 ha).map fun b ↦ (PackedLeaf.package a.1 b.1,a.2+b.2)) =
        some (PackedLeaf.result ts z,v+t) := by
      intro a he;subst a;intro ha
      rw [ht];cases z <;> rfl
    exact go _ hv _
  · have he := ResidualStorage.length ts
    have h := bv.trans (evalMono _ he)
    simp only [budget,eval_add,eval_comp,eval_mul,eval_C,eval_X,eval_ofNat,Nat.mul_assoc]
    omega

def children : (s : SystemReader.Input) → (Fin s.n → ℤ) → Option (Queue s.n × ℕ)
  | ⟨_,0,_,_⟩,_ => none
  | ⟨_,_+1,A,b⟩,d => ProjectedFrontier.run A b d

theorem expands (s : SystemReader.Input) (p : LiftPath.Path s.n k) (d : Fin s.n → ℤ) :
    BranchStep.expand s p d =
      (children s d).map fun a ↦ (a.1.map (PathJoin.attach p),a.2) := by
  obtain ⟨m,n,A,b⟩ := s
  cases n with
  | zero => rfl
  | succ n =>
    simp only [BranchStep.expand,AttachedFrontier.run,children]
    cases ProjectedFrontier.run A b d <;> rfl

end FlatnessBits.PathCarry
