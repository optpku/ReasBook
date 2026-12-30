/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RawLeaf

/-! Pass the output of the path machine directly into the replay procedure.
The dispatch consumes one pop. Neither a queue decomposition nor a path
length is supplied to the executable code. -/
namespace FlatnessBits.DirectLeaf
open LiftPath BranchTape ResidualStorage RawRecord
open PackedLeaf (Valid)
variable {k : ℕ}

theorem terminates {xs : Bits} (h : Valid k xs) : TotalRun.Halts (linked k) xs := by
  obtain ⟨rs,rfl⟩ := h
  obtain ⟨t,ht,_⟩ := extracted_path rs
  exact ⟨t,_,_,ht⟩

def read (k : ℕ) (xs : Bits) (h : Valid k xs) :=
  TotalRun.run (linked k) xs (terminates h)

theorem empty_input (p : LiftPath.Path 0 k) :
    ReplayWords.input p 0 = ResidualPath.encode p := by
  exact List.append_nil _

theorem lawful {xs : Bits} (h : Valid k xs) :
    let a := read k xs h
    ∃ b ys t, TagReader.tag a.1 = some (b,ys,t) ∧ (b = true → ReplayPack.Valid 0 k ys) := by
  obtain ⟨rs,rfl⟩ := h
  obtain ⟨t,ht,_⟩ := extracted_path rs
  rw [read,TotalRun.agrees _ ht]
  suffices ∀ rs : Queue k, ∃ b ys u, TagReader.tag (pathWord rs) = some (b,ys,u) ∧
      (b = true → ReplayPack.Valid 0 k ys) from this rs
  intro qs
  induction qs with
  | nil => exact ⟨false,[],1,rfl,by simp⟩
  | cons r rs ih =>
    rw [pathWord]
    split
    · rename_i hz
      refine ⟨true,_,1,TagReader.tag_cons _ _,fun _ ↦ ?_⟩
      have aux : ∀ n (p : LiftPath.Path n k), n = 0 →
          ReplayPack.Valid 0 k (ResidualPath.encode p) := by
        rintro _ p rfl
        exact ⟨p,0,(empty_input p).symm⟩
      exact aux _ r.path hz
    · exact ih

theorem legal {xs ys : Bits} {t : ℕ} {h : Valid k xs}
    (e : TagReader.tag (read k xs h).1 = some (true,ys,t)) :
    ReplayPack.Valid 0 k ys := by
  obtain ⟨b,z,u,he,hz⟩ := lawful h
  rw [e] at he
  cases he
  exact hz rfl

def recover (k : ℕ) (ys : Bits) (h : ReplayPack.Valid 0 k ys) :=
  let a := ReplayPack.run 0 k ys h
  let b := RoutineRun.attach [false] a.1
  (b.1,a.2+b.2)

def scan (k : ℕ) (xs : Bits) (h : Valid k xs) : Option Bits × ℕ :=
  let a := read k xs h
  match e : TagReader.tag a.1 with
  | none => by exfalso; obtain ⟨_,_,_,he,_⟩ := lawful h; have bad := he.symm.trans e; cases bad
  | some (false,_,u) => (none,a.2+u)
  | some (true,ys,u) =>
    let w := recover k ys (legal e)
    (some w.1,a.2+u+w.2)

theorem no_hit {xs : Bits} {t : ℕ} {h : Valid k xs} (e : read k xs h = ([false],t)) :
    scan k xs h = (none,t+1) := by
  unfold scan
  dsimp only
  split <;> rename_i he <;> rw [e] at he <;>
    simp only [TagReader.tag_cons,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at he
  all_goals simp_all

theorem yes_hit {xs ys : Bits} {t : ℕ} {h : Valid k xs}
    (e : read k xs h = (true::ys,t)) (hy : ReplayPack.Valid 0 k ys) :
    scan k xs h = (some (recover k ys hy).1,t+1+(recover k ys hy).2) := by
  unfold scan
  dsimp only
  split <;> rename_i he <;> rw [e] at he <;>
    simp only [TagReader.tag_cons,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at he
  all_goals simp_all

/-- Same silent instructions up to the first leaf. Only the copy loop
differs. The records behind that leaf are not inspected. -/
theorem paired (before : Queue k) (r : Residual k)
    (hp : ∀ p ∈ before, 0 < p.s.n) (hz : r.s.n = 0) :
    ∃ t, t ≤ 16*((encode before).length+r.s.encode.length)+2 ∧
      ∀ after : Queue k,
        search k (encode (before ++ r::after)) t =
          some ([true],Retained.left r (encode after),t) ∧
        run (linked k) (encode (before ++ r::after)) (t+4*r.path.size) =
          some (true::ResidualPath.encode r.path,t+4*r.path.size) := by
  induction before with
  | nil =>
    obtain ⟨c,hc,_,hb⟩ := system_skip true r.s r.path.dimension
    refine ⟨2+c,by simp only [encode];omega,?_⟩
    intro after
    have he := hc (Retained.left r (encode after))
    rw [show exit true k r.s.n = 25 by simp [exit,hz]] at he
    have aux : ∀ n (p : LiftPath.Path n k), n = 0 → ∀ tail,
        execute (linked k) (2+4*p.size) ⟨25,ResidualPath.encode p ++ tail,[],[]⟩ =
          some (true::ResidualPath.encode p,2+4*p.size) := by
      rintro _ p rfl tail;exact copied p tail
    rw [List.nil_append,show encode (r::after) = record r ++ encode after from rfl,
      record,List.append_assoc,List.append_assoc]
    refine ⟨he (keep _) (f:=2) (c:=2) rfl,?_⟩
    rw [Nat.add_right_comm]
    exact he.run (preserves k) (aux _ r.path hz _)
  | cons p ps ih =>
    obtain ⟨u,hu,hy⟩ := ih (fun v hv ↦ hp v (List.mem_cons_of_mem p hv))
    obtain ⟨c,hc,_,hb⟩ := discard_record p (Nat.ne_of_gt (hp p List.mem_cons_self))
    refine ⟨u+c,?_,?_⟩
    · rw [show encode (p::ps) = record p ++ encode ps from rfl,List.length_append]
      omega
    intro after
    refine ⟨hc _ (keep _) (hy after).1,?_⟩
    rw [Nat.add_right_comm]
    exact (hc _).run (preserves k) (hy after).2

theorem missed (rs : Queue k) (hp : ∀ p ∈ rs, 0 < p.s.n) :
    ∃ t, search k (encode rs) t = some ([false],[],t) ∧
      run (linked k) (encode rs) t = some ([false],t) := by
  induction rs with
  | nil =>
    have e : (linked k)[0]? = some (.pop false 23 3 1) := preserves k rfl True.intro
    have hf : (linked k)[23]? = some (.emit false 24) := by
      exact grow (grow (by rw [prefixCode,List.getElem?_map];rfl))
    have hg : (linked k)[24]? = some .halt := preserves k rfl True.intro
    refine ⟨3,miss k,?_⟩
    change execute (linked k) 3 ⟨0,[],[],[]⟩ = some ([false],3)
    simp [execute,e,hf,hg,advance]
  | cons p ps ih =>
    obtain ⟨u,hu,hy⟩ := ih (fun v hv ↦ hp v (List.mem_cons_of_mem p hv))
    obtain ⟨c,hc,_⟩ := discard_record p (Nat.ne_of_gt (hp p List.mem_cons_self))
    exact ⟨u+c,hc _ (keep _) hu,(hc _).run (preserves k) hy⟩

/-- On the empty terminal vector the assembled word is the path itself. -/
theorem saved (p : LiftPath.Path 0 k) (tail : Bits)
    (h : PathSlice.Valid 0 k (ResidualPath.encode p ++ tail) [])
    (g : ReplayPack.Valid 0 k (ResidualPath.encode p)) :
    RawRecord.recover k (ResidualPath.encode p ++ tail) h =
      let w := recover k (ResidualPath.encode p) g
      (w.1,4*p.size+2*(ResidualPath.encode p).length+4+w.2) := by
  have ha := PathSlice.assembled p tail 0 (PathSlice.starts h)
  rw [empty_input] at ha
  change PathSlice.assemble 0 k (ResidualPath.encode p ++ tail) [] (PathSlice.starts h) = _ at ha
  have aux : ∀ a : Bits × ℕ, a = (ResidualPath.encode p,4*p.size+2*(ResidualPath.encode p).length+4) →
      ∀ ha : ReplayPack.Valid 0 k a.1,
      (let b := ReplayPack.run 0 k a.1 ha
       let c := RoutineRun.attach [false] b.1
       (c.1,a.2+b.2+c.2)) =
      (let w := recover k (ResidualPath.encode p) g
       (w.1,4*p.size+2*(ResidualPath.encode p).length+4+w.2)) := by
    rintro _ rfl _
    simp only [recover,Nat.add_assoc]
  exact aux _ ha (PathSlice.legal h)

theorem args {n : ℕ} (p : LiftPath.Path n k) (hz : n = 0) :
    ReplayPack.Valid 0 k (ResidualPath.encode p) := by
  subst n
  exact ⟨p,0,(empty_input p).symm⟩

theorem saved_at {n : ℕ} (p : LiftPath.Path n k) (hz : n = 0) (tail : Bits)
    (h : PathSlice.Valid 0 k (ResidualPath.encode p ++ tail) []) :
    RawRecord.recover k (ResidualPath.encode p ++ tail) h =
      let w := recover k (ResidualPath.encode p) (args p hz)
      (w.1,4*p.size+2*(ResidualPath.encode p).length+4+w.2) := by
  subst n
  exact saved p tail h _

open Polynomial

theorem answer {n : ℕ} (p : LiftPath.Path n k) (hz : n = 0) :
    ∃ u, recover k (ResidualPath.encode p) (args p hz) = (PackedLeaf.tag (p.apply 0),u) ∧
      (PackedLeaf.tag (p.apply 0)).length < u ∧
      u+(PackedLeaf.tag (p.apply 0)).length ≤
        4*(ReplayPack.budget k).eval (ResidualPath.encode p).length+4 := by
  subst n
  obtain ⟨u,hu,hl,hb⟩ := ReplayPack.certified p 0 ⟨p,0,rfl⟩
  have he : ReplayPack.run 0 k (ResidualPath.encode p) (args p rfl) = (vector (p.apply 0),u) := by
    suffices ∀ xs, xs = ReplayWords.input p 0 → ∀ h, ReplayPack.run 0 k xs h =
        (vector (p.apply 0),u) from this _ (empty_input p).symm _
    rintro _ rfl _
    exact hu
  rw [empty_input] at hb
  rw [recover,he]
  simp only [RoutineRun.attached,List.singleton_append,List.length_cons,List.length_nil,
    PackedLeaf.tag,TapeReplay.encode,Option.elim_some]
  exact ⟨_,rfl,by omega,by omega⟩

/-- For a fixed first leaf both executions return its lifted point, with
identical times for all suffixes. The old route paid for a redundant join. -/
theorem first (before : Queue k) (r : Residual k)
    (hp : ∀ p ∈ before, 0 < p.s.n) (hz : r.s.n = 0) :
    let z := PackedLeaf.tag (r.path.apply 0)
    let l := (ResidualPath.encode r.path).length
    ∃ t, z.length < t ∧
      t+z.length ≤ 16*((encode before).length+r.s.encode.length)+2*l+
        4*(ReplayPack.budget k).eval l+7 ∧
      ∀ (after : Queue k) (h : Valid k (encode (before ++ r::after))),
        scan k (encode (before ++ r::after)) h = (some z,t) ∧
        RawRecord.scan k (encode (before ++ r::after)) h = (some z,t+2*l+3) := by
  obtain ⟨a,ha,hh⟩ := paired before r hp hz
  obtain ⟨u,hu,hl,hb⟩ := answer r.path hz
  dsimp only
  refine ⟨a+4*r.path.size+1+u,by omega,?_,?_⟩
  · have he := ResidualPath.length r.path
    omega
  intro after h
  obtain ⟨ho,hn⟩ := hh after
  have he := from_trace (ys:=some (Retained.left r (encode after))) h ho
  have hd : read k _ h = _ := TotalRun.agrees _ hn
  constructor
  · rw [yes_hit hd (args r.path hz),hu]
  · have hs := saved_at r.path hz (ResidualFrame.pack r.ellipsoid ++ encode after) (path_ok he)
    rw [found he]
    simp only [Retained.left]
    rw [hs]
    simp only [hu]
    congr 1
    omega

theorem absent (rs : Queue k) (hp : ∀ p ∈ rs, 0 < p.s.n) (h : Valid k (encode rs)) :
    ∃ t, scan k (encode rs) h = (none,t+1) ∧ RawRecord.scan k (encode rs) h = (none,t) := by
  obtain ⟨t,ho,hn⟩ := missed rs hp
  have hd : read k _ h = _ := TotalRun.agrees _ hn
  exact ⟨t,no_hit hd,RawRecord.absent (from_trace (ys:=none) h ho)⟩

theorem split_queue (rs : Queue k) :
    (∀ p ∈ rs, 0 < p.s.n) ∨
      ∃ (before : Queue k) (r : Residual k) (after : Queue k),
        rs = before ++ r::after ∧ (∀ p ∈ before, 0 < p.s.n) ∧ r.s.n = 0 := by
  induction rs with
  | nil => exact .inl (by simp)
  | cons r rs ih =>
    by_cases hz : r.s.n = 0
    · exact .inr ⟨[],r,rs,rfl,by simp,hz⟩
    have hr := Nat.pos_of_ne_zero hz
    rcases ih with hp | ⟨a,v,b,rfl,hp,hv⟩
    · exact .inl (List.forall_mem_cons.mpr ⟨hr,hp⟩)
    · exact .inr ⟨r::a,v,b,rfl,List.forall_mem_cons.mpr ⟨hr,hp⟩,hv⟩

theorem miss_margin (rs : Queue k) (hp : ∀ p ∈ rs, 0 < p.s.n) (h : Valid k (encode rs)) :
    ∃ u, FrameCursor.scan k (encode rs) h = some (none,u) ∧
      (RawRecord.scan k (encode rs) h).2 + 1 ≤ 16*u := by
  induction rs with
  | nil =>
    change ∃ u, FrameCursor.scan k [] h = some (none,u) ∧
      (RawRecord.scan k [] h).2 + 1 ≤ 16*u
    rw [FrameCursor.end_scan,RawRecord.absent (RawRecord.nil h)]
    exact ⟨3,rfl,by decide⟩
  | cons r rs ih =>
    have hn := Nat.ne_of_gt (hp r List.mem_cons_self)
    obtain ⟨u,hu,hb⟩ := ih (fun v hv ↦ hp v (List.mem_cons_of_mem r hv)) ⟨rs,rfl⟩
    obtain ⟨i,hi,he⟩ := scan_skip r rs h hn
    have hh : (record r).length ≤ FrameCursor.charge r := by
      have := FrameCursor.record_paid r
      unfold FrameCursor.charge
      omega
    rw [FrameCursor.skip r rs h hn,hu,he]
    exact ⟨_,rfl,by simp only;omega⟩

theorem comparison (rs : Queue k) (h : Valid k (encode rs)) :
    ∃ u, FrameCursor.scan k (encode rs) h = some ((scan k (encode rs) h).1,u) ∧
      (scan k (encode rs) h).2 ≤ 16*u := by
  rcases split_queue rs with hp | ⟨a,r,b,rfl,hp,hz⟩
  · obtain ⟨u,he,hb⟩ := miss_margin rs hp h
    obtain ⟨t,ht,ho⟩ := absent rs hp h
    rw [ht]
    rw [ho] at hb
    exact ⟨u,he,hb⟩
  · obtain ⟨u,he,hb⟩ := RawRecord.comparison _ h
    obtain ⟨t,_,_,hh⟩ := first a r hp hz
    obtain ⟨ht,ho⟩ := hh b h
    rw [ht]
    rw [ho] at he hb
    exact ⟨u,he,by simp only at hb ⊢;omega⟩

end FlatnessBits.DirectLeaf

namespace FlatnessBits.DirectLeaf
open Polynomial LiftPath BranchTape ResidualStorage
open PackedLeaf (Valid)
variable {k : ℕ}

/-- Length of the consumed prefix. At a hit the machine stops before
even the frame of that leaf. This measure is used only in proofs. -/
def consumed : Queue k → ℕ
  | [] => 0
  | r::rs => if r.s.n = 0 then r.s.encode.length+(ResidualPath.encode r.path).length
    else (record r).length + consumed rs

theorem consumed_le (rs : Queue k) : consumed rs ≤ (encode rs).length := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    rw [consumed,show encode (r::rs) = record r ++ encode rs from rfl,List.length_append]
    split
    · rw [record,List.length_append,List.length_append];omega
    · omega

theorem consumed_all (rs : Queue k) (hp : ∀ p ∈ rs, 0 < p.s.n) :
    consumed rs = (encode rs).length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [consumed,if_neg (Nat.ne_of_gt (hp _ List.mem_cons_self)),
      ih (List.forall_mem_cons.mp hp).2,show encode (r::rs) = record r ++ encode rs from rfl,
      List.length_append]

theorem consumed_first (before : Queue k) (r : Residual k) (after : Queue k)
    (hp : ∀ p ∈ before, 0 < p.s.n) (hz : r.s.n = 0) :
    consumed (before ++ r::after) =
      (encode before).length+r.s.encode.length+(ResidualPath.encode r.path).length := by
  induction before with
  | nil =>
    rw [List.nil_append,consumed,if_pos hz]
    simp [encode]
  | cons p ps ih =>
    rw [List.cons_append,consumed,if_neg (Nat.ne_of_gt (hp _ List.mem_cons_self)),
      ih (List.forall_mem_cons.mp hp).2,show encode (p::ps) = record p ++ encode ps from rfl,
      List.length_append]
    omega

noncomputable def limit (k : ℕ) : Polynomial ℕ := 16*X+4*ReplayPack.budget k+7

theorem local_bound (rs : Queue k) (h : Valid k (encode rs)) :
    let a := scan k (encode rs) h
    a.1.elim 0 List.length < a.2 ∧
    a.2 + a.1.elim 0 List.length ≤ (limit k).eval (consumed rs) := by
  simp only [limit,eval_add,eval_mul,eval_ofNat,eval_X]
  rcases split_queue rs with hp | ⟨a,r,b,rfl,hp,hz⟩
  · obtain ⟨u,hu,hb⟩ := RawRecord.extracted_path rs
    obtain ⟨i,_,hi⟩ := missed rs hp
    have e := (Prod.mk.inj (run_unique hu hi)).2
    have hd : read k _ h = _ := TotalRun.agrees _ hi
    rw [no_hit hd,consumed_all rs hp]
    simp only [Option.elim_none]
    omega
  · obtain ⟨t,hl,hb,hh⟩ := first a r hp hz
    rw [(hh b h).1,consumed_first a r b hp hz]
    simp only [Option.elim_some]
    have hm := evalMono (ReplayPack.budget k) (Nat.le_add_left
      (ResidualPath.encode r.path).length ((encode a).length+r.s.encode.length))
    omega

theorem correspondence (rs : Queue k) (h : Valid k (encode rs)) :
    ∃ z u t, FrontierFinish.run rs = some (z,u) ∧
      scan k (encode rs) h = (z.map PackedLeaf.tag,t) ∧
      t + (z.map PackedLeaf.tag).elim 0 List.length ≤ (limit k).eval (consumed rs) := by
  obtain ⟨z,u,t,hr,hs,_⟩ := FrameCursor.scan_cost rs h
  obtain ⟨v,hv,_⟩ := comparison rs h
  have he := (Prod.mk.inj (Option.some.inj (hv.symm.trans hs))).1
  have hb := (local_bound rs h).2
  rw [he] at hb
  exact ⟨z,u,_,hr,Prod.ext he rfl,hb⟩

theorem feasible (rs : Queue k) (hr : ∀ r ∈ rs, r.ready) (h : Valid k (encode rs)) :
    ∃ z t, scan k (encode rs) h = (z.map PackedLeaf.tag,t) ∧
      (match z with
       | none => ∀ r ∈ rs, 0 < r.s.n
       | some x => x ∈ FrontierFinish.region rs) ∧
      t + (z.map PackedLeaf.tag).elim 0 List.length ≤ (limit k).eval (consumed rs) := by
  obtain ⟨_,hf⟩ := FrontierFinish.certified k
  obtain ⟨z,u,he,hz,_⟩ := hf rs hr
  obtain ⟨y,v,t,hy,ht,hb⟩ := correspondence rs h
  rw [he] at hy
  cases hy
  exact ⟨_,_,ht,hz,hb⟩

end FlatnessBits.DirectLeaf
