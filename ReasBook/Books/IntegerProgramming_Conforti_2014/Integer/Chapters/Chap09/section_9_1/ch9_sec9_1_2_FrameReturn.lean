/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FramedReplay

namespace FlatnessBits.FrameReturn
open FramedReplay Polynomial
open LiftPath BranchTape ResidualStorage RawRecord
open PackedLeaf (Valid)
variable {k : ℕ}

def tagged (k : ℕ) (ys : Bits) (h : ReplayPack.Valid 0 k ys) :=
  let a := replay 0 k ys h
  let b := RoutineRun.attach [false] a.1
  (b.1, a.2+b.2)

def scan (k : ℕ) (xs : Bits) (h : Valid k xs) : Option Bits × ℕ :=
  let a := DirectLeaf.read k xs h
  match e : TagReader.tag a.1 with
  | none => by
    exfalso
    obtain ⟨_, _, _, he, _⟩ := DirectLeaf.lawful h
    have bad := he.symm.trans e
    cases bad
  | some (false, _, u) => (none, a.2+u)
  | some (true, ys, u) =>
    let w := tagged k ys (DirectLeaf.legal e)
    (some w.1, a.2+u+w.2)

theorem at_leaf {xs ys : Bits} {h : Valid k xs} {t : ℕ}
    (he : DirectLeaf.read k xs h = (true::ys, t)) (hy : ReplayPack.Valid 0 k ys) :
    scan k xs h = (some (tagged k ys hy).1, t+1+(tagged k ys hy).2) := by
  unfold scan
  dsimp only
  split <;> rename_i hu <;> rw [he] at hu <;>
    simp only [TagReader.tag_cons, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hu
  all_goals simp_all

theorem same {xs : Bits} (h : Valid k xs) :
    (scan k xs h).1 = (ReplaySpace.scan k xs h).1 := by
  simp only [scan, ReplaySpace.scan]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [he] at hu <;> cases hu
  · simp only [tagged, ReplaySpace.tagged, (comparison (DirectLeaf.legal he)).1]

open ReplaySpace (replaceFrame prefix_only)
theorem terminal {n : ℕ} (p : LiftPath.Path n k) (hz : n = 0) :
    ∃ u, tagged k (ResidualPath.encode p) (DirectLeaf.args p hz) =
        (PackedLeaf.tag (p.apply 0), u) ∧
      (PackedLeaf.tag (p.apply 0)).length < u ∧
      u+(PackedLeaf.tag (p.apply 0)).length ≤
        4*(budget k).eval (ResidualPath.encode p).length+4 := by
  subst n
  obtain ⟨u, hu, hl, hb⟩ := certified p 0 ⟨p, 0, rfl⟩
  have he : replay 0 k (ResidualPath.encode p) (DirectLeaf.args p rfl) =
      (vector (p.apply 0), u) := by
    suffices ∀ xs, xs = ReplayWords.input p 0 → ∀ h, replay 0 k xs h =
        (vector (p.apply 0), u) from this _ (DirectLeaf.empty_input p).symm _
    rintro _ rfl _
    exact hu
  rw [DirectLeaf.empty_input] at hb
  rw [tagged, he]
  simp only [RoutineRun.attached, List.singleton_append, List.length_cons, List.length_nil,
    PackedLeaf.tag, TapeReplay.encode, Option.elim_some]
  exact ⟨_, rfl, by omega, by omega⟩

theorem first (before : Queue k) (r : Residual k)
    (hp : ∀ p ∈ before, 0 < p.s.n) (hz : r.s.n = 0) :
    let z := PackedLeaf.tag (r.path.apply 0)
    let l := (ResidualPath.encode r.path).length
    ∃ t, z.length < t ∧
      t+z.length ≤ 16*((encode before).length+r.s.encode.length)+2*l+
        4*(budget k).eval l+7 ∧
      ∀ (e : Option Bits) (after : Queue k)
        (h : Valid k (encode (before ++ replaceFrame r e::after))),
        scan k _ h = (some z, t) := by
  obtain ⟨i, hi, he⟩ := prefix_only before r hp hz
  obtain ⟨u, hu, hl, hb⟩ := terminal r.path hz
  dsimp only
  refine ⟨i+1+u, by omega, ?_, ?_⟩
  · have := ResidualPath.length r.path
    omega
  intro e after h
  have hw : encode (before ++ replaceFrame r e::after) =
      encode before ++ (r.s.encode ++
        (ResidualPath.encode r.path ++ (ResidualFrame.pack e ++ encode after))) := by
    simp only [encode, List.flatMap_append, List.flatMap_cons, record, replaceFrame, List.append_assoc]
  have hg : DirectLeaf.read k _ h = (true::ResidualPath.encode r.path, i) := by
    apply TotalRun.agrees _ (f:=i)
    rw [hw]
    exact he _
  rw [at_leaf hg (DirectLeaf.args r.path hz), hu]

noncomputable def limit (k : ℕ) : Polynomial ℕ := 16*X+4*budget k+7

theorem negative (rs : Queue k) (hp : ∀ p ∈ rs, 0 < p.s.n) (h : Valid k (encode rs)) :
    ∃ t, scan k _ h = (none, t) ∧ (encode rs).length < t ∧ t ≤ 16*(encode rs).length+4 := by
  obtain ⟨t, he, hl, hb⟩ := ReplaySpace.negative rs hp h
  refine ⟨t, ?_, hl, hb⟩
  obtain ⟨u, _, hu⟩ := DirectLeaf.missed rs hp
  have hd : DirectLeaf.read k _ h = _ := TotalRun.agrees _ hu
  rw [← he]
  simp only [scan, ReplaySpace.scan]
  split <;> rename_i hy <;> rw [hd, TagReader.tag_cons] at hy <;> cases hy
  split <;> rename_i hz <;> rw [hd, TagReader.tag_cons] at hz <;> cases hz
  rfl
theorem local_bound (rs : Queue k) (h : Valid k (encode rs)) :
    let a := scan k (encode rs) h
    a.1.elim 0 List.length < a.2 ∧
    a.2 + a.1.elim 0 List.length ≤ (limit k).eval (DirectLeaf.consumed rs) := by
  simp only [limit, eval_add, eval_mul, eval_ofNat, eval_X]
  rcases DirectLeaf.split_queue rs with hp | ⟨a, r, b, rfl, hp, hz⟩
  · obtain ⟨t, ht, hl, hb⟩ := negative rs hp h
    rw [ht, DirectLeaf.consumed_all rs hp]
    simp only [Option.elim_none]
    omega
  · obtain ⟨t, hl, hb, hh⟩ := first a r hp hz
    have he : scan k (encode (a ++ r::b)) h = (some (PackedLeaf.tag (r.path.apply 0)), t) :=
      hh r.ellipsoid b h
    rw [he, DirectLeaf.consumed_first a r b hp hz]
    simp only [Option.elim_some]
    have hm := evalMono (budget k) (Nat.le_add_left
      (ResidualPath.encode r.path).length ((encode a).length+r.s.encode.length))
    omega

theorem feasible (rs : Queue k) (hr : ∀ r ∈ rs, r.ready) (h : Valid k (encode rs)) :
    ∃ z t, scan k (encode rs) h = (z.map PackedLeaf.tag, t) ∧
      (match z with
       | none => ∀ r ∈ rs, 0 < r.s.n
       | some x => x ∈ FrontierFinish.region rs) ∧
      t + (z.map PackedLeaf.tag).elim 0 List.length ≤ (limit k).eval (DirectLeaf.consumed rs) := by
  obtain ⟨z, u, hu, hz, _⟩ := ReplaySpace.feasible rs hr h
  have he : (scan k _ h).1 = z.map PackedLeaf.tag := (same h).trans (congrArg Prod.fst hu)
  have hb := (local_bound rs h).2
  rw [he] at hb
  exact ⟨z, _, Prod.ext he rfl, hz, hb⟩

end FlatnessBits.FrameReturn

namespace FlatnessBits.FrameReturn
open PathCursor LiftPath FramedReplay Polynomial
open ReplaySpace (replaceFrame)
def point (k : ℕ) (v : View) (bs : Bits) (h : PathSlice.Valid v.body.width k v.raw bs) :=
  let x := PathSlice.assemble v.body.width k v.raw bs (PathSlice.starts h)
  let a := replay v.body.width k x.1 (PathSlice.legal h)
  let b := RoutineRun.attach [false] a.1
  (b.1, x.2+a.2+b.2)

theorem point_execution {k : ℕ} (r : Residual k) (z : Fin r.s.n → ℤ) :
    let bs := vector z
    let l := (ResidualPath.encode r.path).length+bs.length
    let out := PackedLeaf.tag (r.path.apply z)
    ∃ t, out.length < t ∧ t+out.length ≤ 4*l+4*(budget k).eval l+8 ∧
      ∀ (e : Option Bits) (tail : Bits),
        let v := view (replaceFrame r e) tail
        ∀ h : PathSlice.Valid v.body.width k v.raw bs, point k v bs h = (out, t) := by
  let xs := ReplayWords.input r.path z
  let u := vector (r.path.apply z)
  let a := 4*r.path.size+2*xs.length+4
  obtain ⟨i, hi, hl, hb⟩ := certified r.path z ⟨r.path, z, rfl⟩
  have eq : xs.length = (ResidualPath.encode r.path).length+(vector z).length :=
    List.length_append
  have hp := ResidualPath.length r.path
  change u.length < i at hl
  change i ≤ (budget k).eval xs.length at hb
  rw [eq] at hb
  refine ⟨a+i+(1+2*u.length+2), ?_, ?_, ?_⟩
  · change (false::u).length < _
    rw [List.length_cons]
    omega
  · change _ + (false::u).length ≤ _
    rw [List.length_cons]
    unfold a
    omega
  intro e tail v h
  have transfer : ∀ x : Bits × ℕ, x = (xs, a) →
      ∀ hx : ReplayPack.Valid r.s.n k x.1,
      (let b := replay r.s.n k x.1 hx
       let c := RoutineRun.attach [false] b.1
       (c.1, x.2+b.2+c.2)) =
      (PackedLeaf.tag (r.path.apply z), a+i+(1+2*u.length+2)) := by
    rintro _ rfl _
    unfold xs
    simp only [hi, RoutineRun.attached]
    rfl
  exact transfer _ (PathSlice.assembled r.path (ResidualFrame.pack e ++ tail) z
    (PathSlice.starts h)) (PathSlice.legal h)

end FlatnessBits.FrameReturn
