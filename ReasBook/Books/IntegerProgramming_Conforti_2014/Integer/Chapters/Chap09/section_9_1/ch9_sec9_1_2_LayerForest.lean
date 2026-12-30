/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerJoined

/-! One iteration of the queue preserves uniqueness also across the
unprocessed suffix. Indices in the result refer to the complete queue. -/
namespace FlatnessBits.LayerForest
open BranchTape BranchSearch LiftPath LayerSource
open FrontierFinish (region)
open ResidualStorage (encode)
variable {m n k : ℕ}

def Separate (rs : Queue k) :=
  (rs.Pairwise fun x y ↦ Disjoint x.image y.image) ∧
  ∀ r ∈ rs, Function.Injective r.path.apply

theorem attached {rs : Queue n} (h : Separate rs)
    (p : LiftPath.Path n k) (hp : Function.Injective p.apply) :
    Separate (rs.map (PathJoin.attach p)) := by
  constructor
  · apply List.pairwise_map.mpr
    refine h.1.imp ?_
    intro r s hrs
    apply Set.disjoint_left.mpr
    rintro z ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
    have he := hp ((p.join_apply r.path u).symm.trans
      (eu.trans (ev.symm.trans (p.join_apply s.path v))))
    have hmem : r.path.apply u ∈ r.image := ⟨u,hu,rfl⟩
    exact Set.disjoint_left.mp hrs hmem ⟨v,hv,he.symm⟩
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    intro x y he
    exact h.2 r hr (hp ((p.join_apply r.path x).symm.trans
      (he.trans (p.join_apply r.path y))))

theorem replace {r : Residual k} {rs ys : Queue k} (h : Separate (r::rs))
    (hy : Separate ys) (he : region ys = r.image) :
    Separate (ys ++ rs) ∧ region (ys ++ rs) = region (r::rs) := by
  obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h.1
  refine ⟨⟨List.pairwise_append.mpr ⟨hy.1,hb,?_⟩,?_⟩,?_⟩
  · intro v hv s hs
    refine Set.disjoint_left.mpr fun z hz hw ↦ Set.disjoint_left.mp (ha s hs) ?_ hw
    rw [← he]
    exact Set.mem_iUnion₂.mpr ⟨v,hv,hz⟩
  · intro v hv
    exact (List.mem_append.mp hv).elim (hy.2 v) (fun hv ↦ h.2 v (List.mem_cons_of_mem _ hv))
  · have hu (l s : Queue k) : region (l ++ s) = region l ∪ region s := by
      ext z
      simp only [region,Set.mem_iUnion,List.mem_append,Set.mem_union]
      grind
    rw [hu,he]
    ext z
    simp [region]

theorem output (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (p : LiftPath.Path (n + 1) k) (e : Option Bits) (rs : Queue k)
    (hp : IsCompact (rational_matrix_polyhedron A b))
    (d : FlatDirectionCertificate (rational_matrix_polyhedron A b))
    (xs : Bits) (u : ℕ) (hu : ReadSystem.many CompactSigned.int (n + 1) xs = some (d.1, [], u))
    (tail ys : Bits) (t : ℕ)
    (ht : @ReturnControl.direction LayerFeed.driver k ⟨m, n + 1, A, b⟩
      (ResidualPath.encode p ++ tail) ⟨p, tail, rfl⟩ xs = some (.inr ys, t))
    (h : Separate (⟨⟨m, n + 1, A, b⟩, e, p⟩ :: rs)) :
    ∃ zs : Queue k, ys ++ encode rs = encode zs ∧ Separate zs ∧
      ∀ z, z ∈ region (⟨⟨m, n + 1, A, b⟩, e, p⟩ :: rs) ↔ ∃! q, replay zs z q := by
  let s : SystemReader.Input := ⟨m, n + 1, A, b⟩
  obtain ⟨vs,w,hw,hb,hr,hd,he,_⟩ := LayerRecovery.partitioned A b hp d.1 d.2.1
  obtain ⟨y,v,hv,hy,_⟩ := LayerReturn.direction s p tail d.1 vs w hw hr
  obtain ⟨_,hx,_⟩ := LayerReturn.padding s _ ⟨p, tail, rfl⟩ d.1 hu hv
  have hy' := (Prod.mk.inj (Option.some.inj (hx.symm.trans ht))).1
  subst y
  have hs : Separate vs := ⟨hd,LayerBill.injective A b d.1 hb⟩
  have ha := attached hs p (h.2 _ List.mem_cons_self)
  have hm := PathJoin.region p vs
  rw [he] at hm
  obtain ⟨hsep,hreg⟩ := replace h ha hm
  refine ⟨_,?_,hsep,fun z ↦ ?_⟩
  · rw [hy.1,encode,encode,encode,List.flatMap_append]
  · rw [← hreg]
    exact complete _ hsep.1 hsep.2 z

theorem seed (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
    (hp : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ a t, CompactDescent.run A b (system A b) = some (a,t) ∧
      Separate a.toList ∧ region a.toList = points A b := by
  obtain ⟨_,hf⟩ := CompactDescent.certified k
  obtain ⟨a,t,h,ha,_⟩ := hf A b hp
  refine ⟨a,t,h,?_,?_⟩
  · have hi := LayerPaths.run m k _ _ _ a t h
    refine ⟨by cases a <;> simp,fun r hr ↦ hi _ ?_⟩
    simpa using hr
  · cases a with
    | none =>
      have he : points A b = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun x hx ↦ ha (contains_integral_point_iff.mpr ⟨x,hx⟩))
      simp [region,he]
    | some r => simp [region,ha.2]

theorem stored (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (p : LiftPath.Path (n + 1) k) (e : Option Bits) (rs : Queue k)
    (hp : IsCompact (rational_matrix_polyhedron A b))
    (d : FlatDirectionCertificate (rational_matrix_polyhedron A b))
    (xs : Bits) (u : ℕ) (hu : ReadSystem.many CompactSigned.int (n + 1) xs = some (d.1, [], u))
    (tail ys : Bits) (t : ℕ)
    (ht : @ReturnControl.direction LayerFeed.driver k ⟨m, n + 1, A, b⟩
      (ResidualPath.encode p ++ tail) ⟨p, tail, rfl⟩ xs = some (.inr ys, t))
    (h : Separate (⟨⟨m, n + 1, A, b⟩, e, p⟩ :: rs)) :
    ∃! zs : Queue k, WireJoin.push ys (encode rs) =
        (encode zs,10*ys.length+4*(encode rs).length+11) ∧ Separate zs ∧
      ∀ z, z ∈ region (⟨⟨m, n + 1, A, b⟩, e, p⟩ :: rs) ↔ ∃! q, replay zs z q := by
  obtain ⟨zs,hz,hs,he⟩ := output A b p e rs hp d xs u hu tail ys t ht h
  rw [WireJoin.push_eq,QueueOutput.pushed,hz]
  refine ⟨zs,⟨rfl,hs,he⟩,fun w hw ↦ ?_⟩
  exact ResidualStorage.injective k (Prod.mk.inj hw.1).1.symm

end FlatnessBits.LayerForest
