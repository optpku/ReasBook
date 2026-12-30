/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FieldReload

namespace FlatnessBits.LoadedReplay
open LiftPath Binary ReadSystem ReplayWords
open WideRows (words)
variable {k n : ℕ}

def read (k : ℕ) (r : Bits) : (n : ℕ) → Parser (Fin n → Bits)
  | 0 => if k = 0 then FieldReload.vec r 0 else fun _ ↦ none
  | n+1 => fun xs ↦
    if k = n+1 then FieldReload.vec r (n+1) xs
    else do
      let (d,ys,t) ← FieldReload.mat r (n+1) n xs
      let (o,zs,u) ← FieldReload.vec r (n+1) ys
      let (p,bs,v) ← read k r n zs
      let (out,w) ← affine d o p
      let z ← index (n+1) out
      return (z,bs,t+u+v+w)

theorem execution (p : LiftPath.Path k n) (z : Fin k → ℤ) (r tail : Bits)
    (hl : (input p z ++ tail).length ≤ r.length) :
    ∃ t, read k r n (input p z ++ tail) = some (words r (p.apply z),tail,t) ∧
      cost r z p ≤ t ∧ t ≤ 4*cost r z p := by
  induction p with
  | stop =>
    have e : read k r k = FieldReload.vec r k := by cases k <;> simp [read]
    have hw : EncodingSize.integerVector z ≤ r.length := by
      rw [List.length_append,ReplayWords.length,ReplayWords.size,Path.size] at hl
      omega
    rw [e,cost]
    exact FieldReload.vector_spec r z tail hw hl
  | @step j D o p ih =>
    have hk : k ≠ j+1 := Nat.ne_of_lt (Nat.lt_succ_of_le p.dimension)
    have hi : input (.step D o p) z =
        ResidualPath.rows D ++ (vector o ++ input p z) := by
      simp only [input,ResidualPath.encode,List.append_assoc]
    rw [hi,List.append_assoc,List.append_assoc] at hl ⊢
    have hs := hl
    simp only [List.length_append,ResidualPath.rows_length,RestoreSize.vector_bits] at hs
    have hl' : (vector o ++ (input p z ++ tail)).length ≤ r.length := by
      rw [List.length_append,List.length_append,RestoreSize.vector_bits];omega
    obtain ⟨t,ht,lt,ut⟩ := FieldReload.matrix_spec r D _ (by omega) hl
    obtain ⟨u,hu,lu,uu⟩ := FieldReload.vector_spec r o _ (by omega) hl'
    obtain ⟨v,hv,lv,uv⟩ := ih (by rw [List.length_append];omega)
    have ha : affine (fun i ↦ words r (D i)) (words r o) (words r (p.apply z)) =
        some (List.ofFn (words r (Path.apply (.step D o p) z)),affineCost (j+1) j r.length) :=
      affine_word _ _ _ _
    rw [cost]
    refine ⟨t+u+v+affineCost (j+1) j r.length,?_,by omega,by omega⟩
    simp only [read,if_neg hk,ht,Option.bind_eq_bind,Option.bind_some,hu,hv,
      ha,tabulate,Option.pure_def]

open ReplaySpace (prepare buffer prepared width ticks)
open ReplayPack (Valid)

def data (k n : ℕ) (xs : Bits) : Option ((Fin n → Bits) × ℕ) := do
  let (r,ys,t) := prepare n.factorial xs
  let (z,tail,u) ← read k r n ys
  let v ← TagReader.finish tail
  return (z,t+u+v)

theorem computation (p : LiftPath.Path k n) (z : Fin k → ℤ) :
    let r := buffer n (input p z)
    let t := ticks n.factorial (input p z).length+cost r z p+2
    ∃ u, data k n (input p z) = some (words r (p.apply z),u) ∧ t ≤ u ∧ u ≤ 4*t := by
  let r := buffer n (input p z)
  have hw : (input p z ++ []).length ≤ r.length := by
    rw [List.append_nil]
    unfold r
    rw [width]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)
  obtain ⟨u,hu,hl,hb⟩ := execution p z r [] hw
  rw [List.append_nil] at hu
  unfold r at hl hb
  refine ⟨ticks n.factorial (input p z).length+u+2,?_,by omega,by omega⟩
  rw [data,prepared]
  change (do
    let (v,tail,t) ← read k r n (input p z)
    let w ← TagReader.finish tail
    return (v,ticks n.factorial (input p z).length+t+w)) = _
  rw [hu];rfl

theorem produced {xs : Bits} (h : Valid k n xs) : (data k n xs).isSome := by
  obtain ⟨p,z,rfl⟩ := h
  obtain ⟨u,hu,_⟩ := computation p z
  rw [hu];rfl

def fetch (k n : ℕ) (xs : Bits) (h : Valid k n xs) :=
  (data k n xs).get (produced h)

theorem compared {xs : Bits} (h : Valid k n xs) :
    let a := fetch k n xs h
    let b := ReplaySpace.fetch k n xs h
    a.1 = b.1 ∧ b.2 ≤ a.2 ∧ a.2 ≤ 4*b.2 := by
  obtain ⟨p,z,rfl⟩ := h
  obtain ⟨u,hu,hl,hb⟩ := computation p z
  dsimp only
  rw [fetch,Option.get_of_eq_some _ hu,ReplaySpace.fetched]
  exact ⟨rfl,hl,hb⟩

theorem legal {xs : Bits} (h : Valid k n xs) : ReplayPack.Good (fetch k n xs h).1 := by
  rw [(compared h).1]
  exact ReplaySpace.legal h

def replay (k n : ℕ) (xs : Bits) (h : Valid k n xs) : Bits × ℕ :=
  let a := fetch k n xs h
  let b := ReplayPack.write n a.1 (legal h)
  (b.1,a.2+b.2)

theorem comparison {xs : Bits} (h : Valid k n xs) :
    let a := replay k n xs h
    let b := ReplaySpace.replay k n xs h
    a.1 = b.1 ∧ b.2 ≤ a.2 ∧ a.2 ≤ 4*b.2 := by
  have eq : ∀ u v : Fin n → Bits, u = v → ∀ (hu : ReplayPack.Good u) (hv : ReplayPack.Good v),
      ReplayPack.write n u hu = ReplayPack.write n v hv := by
    rintro _ _ rfl _ _
    rfl
  obtain ⟨he,hl,hu⟩ := compared h
  simp only [replay,ReplaySpace.replay,eq _ _ he (legal h) (ReplaySpace.legal h)]
  exact ⟨True.intro,by omega,by omega⟩

open Polynomial
theorem certified (p : LiftPath.Path k n) (z : Fin k → ℤ) (h : Valid k n (input p z)) :
    ∃ u, replay k n (input p z) h = (vector (p.apply z),u) ∧
      (vector (p.apply z)).length < u ∧ u ≤ (4*ReplaySpace.budget n).eval (input p z).length := by
  obtain ⟨t,ht,hl,hb⟩ := ReplaySpace.certified p z h
  obtain ⟨he,hu,hv⟩ := comparison h
  rw [ht] at he hu hv
  simp only at he hu hv
  rw [eval_mul,eval_ofNat]
  exact ⟨_,Prod.ext he rfl,hl.trans_le hu,hv.trans (Nat.mul_le_mul_left _ hb)⟩

end FlatnessBits.LoadedReplay

namespace FlatnessBits.LoadedReplay
open LiftPath BranchTape ResidualStorage RawRecord
open PackedLeaf (Valid)
variable {k : ℕ}

def tagged (k : ℕ) (ys : Bits) (h : ReplayPack.Valid 0 k ys) :=
  let a := replay 0 k ys h
  let b := RoutineRun.attach [false] a.1
  (b.1,a.2+b.2)

def scan (k : ℕ) (xs : Bits) (h : Valid k xs) : Option Bits × ℕ :=
  let a := DirectLeaf.read k xs h
  match e : TagReader.tag a.1 with
  | none => by
    exfalso
    obtain ⟨_,_,_,he,_⟩ := DirectLeaf.lawful h
    have bad := he.symm.trans e
    cases bad
  | some (false,_,u) => (none,a.2+u)
  | some (true,ys,u) =>
    let w := tagged k ys (DirectLeaf.legal e)
    (some w.1,a.2+u+w.2)

theorem tagged_cost {xs : Bits} (h : ReplayPack.Valid 0 k xs) :
    let a := tagged k xs h
    let b := ReplaySpace.tagged k xs h
    a.1 = b.1 ∧ b.2 ≤ a.2 ∧ a.2 ≤ 4*b.2 := by
  obtain ⟨he,hl,hb⟩ := comparison h
  simp only [tagged,ReplaySpace.tagged,he]
  exact ⟨True.intro,by omega,by omega⟩

theorem scan_cost {xs : Bits} (h : Valid k xs) :
    let a := scan k xs h
    let b := ReplaySpace.scan k xs h
    a.1 = b.1 ∧ b.2 ≤ a.2 ∧ a.2 ≤ 4*b.2 := by
  simp only [scan,ReplaySpace.scan]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [he] at hu <;> cases hu
  · obtain ⟨_,_,_,hu,_⟩ := DirectLeaf.lawful h
    rw [he] at hu
    contradiction
  · exact ⟨rfl,le_rfl,by omega⟩
  · obtain ⟨eq,hl,hb⟩ := tagged_cost (DirectLeaf.legal he)
    exact ⟨congrArg some eq,by omega,by omega⟩

/-- Skipping a nonterminal record changes the cost by precisely the
length of its silent trace. None of that prefix is recopied by replay. -/
theorem skipped (r : Residual k) (rs : Queue k) (h : Valid k (encode (r::rs)))
    (hn : r.s.n ≠ 0) :
    ∃ c, c ≤ 16*(record r).length ∧
      scan k (encode (r::rs)) h =
        let a := scan k (encode rs) ⟨rs,rfl⟩
        (a.1,c+a.2) := by
  obtain ⟨c,hc,_,hb⟩ := discard_record r hn
  obtain ⟨u,hu,_⟩ := extracted_path rs
  have he : run (linked k) (encode (r::rs)) (u+c) = some (pathWord rs,u+c) :=
    (hc _).run (preserves k) hu
  have hw : DirectLeaf.read k _ h = _ := TotalRun.agrees _ he
  have ht : DirectLeaf.read k (encode rs) ⟨rs,rfl⟩ = _ := TotalRun.agrees _ hu
  refine ⟨c,hb,?_⟩
  simp only [scan]
  split <;> rename_i e <;> split <;> rename_i g <;>
    rw [hw] at e <;> rw [ht] at g <;> rw [e] at g <;> cases g
  · obtain ⟨_,_,_,hx,_⟩ := DirectLeaf.lawful h
    rw [hw,e] at hx
    contradiction
  · rw [hw,ht];simp only;congr 1;omega
  · simp only [hw,ht];congr 1;omega

theorem at_leaf {xs ys : Bits} {h : Valid k xs} {t : ℕ}
    (he : DirectLeaf.read k xs h = (true::ys,t)) (hy : ReplayPack.Valid 0 k ys) :
    scan k xs h = (some (tagged k ys hy).1,t+1+(tagged k ys hy).2) := by
  unfold scan
  dsimp only
  split <;> rename_i hu <;> rw [he] at hu <;>
    simp only [TagReader.tag_cons,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at hu
  all_goals simp_all

theorem extra {xs : Bits} (h : ReplayPack.Valid 0 k xs) :
    (tagged k xs h).1 = (DirectLeaf.recover k xs h).1 ∧
    (tagged k xs h).2 ≤ 4*((DirectLeaf.recover k xs h).2+3*xs.length) := by
  obtain ⟨he,_,hb⟩ := tagged_cost h
  obtain ⟨hv,ht⟩ := ReplaySpace.comparison h
  have hm := ReplaySpace.overhead k xs.length
  unfold ReplaySpace.setupCost at hm
  rw [he]
  simp only [ReplaySpace.tagged,DirectLeaf.recover,hv] at hb ⊢
  exact ⟨True.intro,by omega⟩

theorem scaled (rs : Queue k) (h : Valid k (encode rs)) :
    ∃ u, FrameCursor.scan k (encode rs) h = some ((scan k (encode rs) h).1,u) ∧
      (scan k (encode rs) h).2 ≤ 16*u := by
  induction rs with
  | nil =>
    obtain ⟨he,_,ht⟩ := scan_cost h
    obtain ⟨t,hx,_,hb⟩ := ReplaySpace.negative [] (by simp) h
    rw [hx] at he ht
    change t ≤ 16*0+4 at hb
    change (scan k [] h).1 = none at he
    change (scan k [] h).2 ≤ 4*t at ht
    change ∃ u, FrameCursor.scan k [] h = some ((scan k [] h).1,u) ∧ (scan k [] h).2 ≤ 16*u
    rw [FrameCursor.end_scan]
    exact ⟨3,by rw [he],by omega⟩
  | cons r rs ih =>
    have hh : (record r).length ≤ FrameCursor.charge r := by
      have := FrameCursor.record_paid r
      unfold FrameCursor.charge
      omega
    by_cases hz : r.s.n = 0
    · obtain ⟨i,hi,ht⟩ := DirectLeaf.paired [] r (by simp) hz
      have hr : DirectLeaf.read k _ h = _ := TotalRun.agrees _ (ht rs).2
      have hy := DirectLeaf.args r.path hz
      obtain ⟨he,hb⟩ := extra hy
      have hv : PathSlice.Valid 0 k (Retained.left r (encode rs)) [] :=
        path_ok (from_trace (ys:=some (Retained.left r (encode rs))) h (ht rs).1)
      have hs := (RawRecord.recovered r rs hz hv).symm.trans
        (DirectLeaf.saved_at r.path hz (ResidualFrame.pack r.ellipsoid ++ encode rs) hv)
      rw [FrameCursor.stop r rs h hz,at_leaf hr hy]
      simp only [hs,he]
      have hzero : (encode ([] : Queue k)).length = 0 := rfl
      rw [hzero] at hi
      rw [record,List.length_append,List.length_append,ResidualFrame.length] at hh
      exact ⟨_,rfl,by omega⟩
    · obtain ⟨u,hu,hb⟩ := ih ⟨rs,rfl⟩
      obtain ⟨i,hi,he⟩ := skipped r rs h hz
      rw [FrameCursor.skip r rs h hz,hu,he]
      exact ⟨_,rfl,by simp only;omega⟩

open Polynomial
theorem local_bound (rs : Queue k) (h : Valid k (encode rs)) :
    let a := scan k (encode rs) h
    a.1.elim 0 List.length < a.2 ∧
    a.2+a.1.elim 0 List.length ≤ (4*ReplaySpace.limit k).eval (DirectLeaf.consumed rs) := by
  obtain ⟨he,hl,hb⟩ := scan_cost h
  obtain ⟨hv,ht⟩ := ReplaySpace.local_bound rs h
  simp only [he,eval_mul,eval_ofNat]
  exact ⟨hv.trans_le hl,by omega⟩

theorem feasible (rs : Queue k) (hr : ∀ r ∈ rs, r.ready) (h : Valid k (encode rs)) :
    ∃ z t, scan k (encode rs) h = (z.map PackedLeaf.tag,t) ∧
      (match z with
       | none => ∀ r ∈ rs, 0 < r.s.n
       | some x => x ∈ FrontierFinish.region rs) ∧
      t + (z.map PackedLeaf.tag).elim 0 List.length ≤
        (4*ReplaySpace.limit k).eval (DirectLeaf.consumed rs) := by
  obtain ⟨z,u,hu,hz,_⟩ := ReplaySpace.feasible rs hr h
  have he : (scan k (encode rs) h).1 = z.map PackedLeaf.tag := (scan_cost h).1.trans (congrArg Prod.fst hu)
  have hb := (local_bound rs h).2
  rw [he] at hb
  exact ⟨z,_,Prod.ext he rfl,hz,hb⟩

end FlatnessBits.LoadedReplay

namespace FlatnessBits.LoadedReplay
open LiftPath Binary ReadSystem ReplayWords QueuePathWriter
open WideRows (words)
open FieldReload (ledger append_cost)
open ReplaySpace (buffer width prepared ticks)
variable {k n : ℕ}

theorem read_exact (p : LiftPath.Path k n) (z : Fin k → ℤ) (r tail : Bits)
    (hl : (input p z ++ tail).length ≤ r.length) :
    read k r n (input p z ++ tail) = some (words r (p.apply z),tail,
      cost r z p + ledger r tail (fields p ++ List.ofFn z)) := by
  induction p with
  | stop =>
    have e : read k r k = FieldReload.vec r k := by cases k <;> simp [read]
    have hw : EncodingSize.integerVector z ≤ r.length := by
      rw [List.length_append,ReplayWords.length,ReplayWords.size,Path.size] at hl
      omega
    rw [e,cost]
    exact FieldReload.vector_exact r z tail hw
  | @step j D o p ih =>
    have hk : k ≠ j+1 := Nat.ne_of_lt (Nat.lt_succ_of_le p.dimension)
    have hi : input (.step D o p) z =
        ResidualPath.rows D ++ (vector o ++ input p z) := by
      simp only [input,ResidualPath.encode,List.append_assoc]
    rw [hi,List.append_assoc,List.append_assoc] at hl ⊢
    simp only [List.length_append,ResidualPath.rows_length,RestoreSize.vector_bits] at hl
    have ht := FieldReload.matrix_exact r D (vector o ++ (input p z ++ tail)) (by omega)
    have hu := FieldReload.vector_exact r o (input p z ++ tail) (by omega)
    have hv := ih (by rw [List.length_append];omega)
    have ha : affine (fun i ↦ words r (D i)) (words r o) (words r (p.apply z)) =
        some (List.ofFn (words r (Path.apply (.step D o p) z)),affineCost (j+1) j r.length) :=
      affine_word _ _ _ _
    have he : (fields p ++ List.ofFn z).flatMap integer = input p z := by
      rw [List.flatMap_append,QueuePathWriter.data];rfl
    rw [cost,fields,List.append_assoc,List.append_assoc,append_cost,append_cost,
      List.flatMap_append,he,List.append_assoc]
    simp only [read,if_neg hk,ht,Option.bind_eq_bind,Option.bind_some,hu,hv,
      ha,tabulate,Option.pure_def]
    change some (_,_,_) = some (_,_,_ +
      (ledger r (vector o ++ (input p z ++ tail)) _ +
      (ledger r (input p z ++ tail) _ + _)))
    congr 3
    omega

theorem fetch_exact (p : LiftPath.Path k n) (z : Fin k → ℤ)
    (h : ReplayPack.Valid k n (input p z)) :
    (fetch k n (input p z) h).2 = (ReplaySpace.fetch k n (input p z) h).2 +
      ledger (buffer n (input p z)) [] (fields p ++ List.ofFn z) := by
  let r := buffer n (input p z)
  have hw : (input p z ++ []).length ≤ r.length := by
    rw [List.append_nil]
    unfold r
    rw [width]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)
  have he := read_exact p z r [] hw
  rw [List.append_nil] at he
  have hd : data k n (input p z) = some (words r (p.apply z),
      ticks n.factorial (input p z).length +
      (cost r z p + ledger r [] (fields p ++ List.ofFn z)) + 2) := by
    rw [data,prepared]
    change (do
      let (v,tail,t) ← read k r n (input p z)
      let w ← TagReader.finish tail
      return (v,ticks n.factorial (input p z).length+t+w)) = _
    rw [he];rfl
  rw [fetch,Option.get_of_eq_some _ hd,ReplaySpace.fetched]
  simp only [r]
  omega

/-- The difference is the sum over the actual remaining input at each field.
It counts both writing the new tape and transferring its width markers. -/
theorem exact_overhead (p : LiftPath.Path k n) (z : Fin k → ℤ)
    (h : ReplayPack.Valid k n (input p z)) :
    (replay k n (input p z) h).2 = (ReplaySpace.replay k n (input p z) h).2 +
      ledger (buffer n (input p z)) [] (fields p ++ List.ofFn z) := by
  have eq : ∀ u v : Fin n → Bits, u = v → ∀ (hu : ReplayPack.Good u) (hv : ReplayPack.Good v),
      ReplayPack.write n u hu = ReplayPack.write n v hv := by
    rintro _ _ rfl _ _
    rfl
  simp only [replay,ReplaySpace.replay,eq _ _ (compared h).1 (legal h) (ReplaySpace.legal h),
    fetch_exact p z h]
  omega

end FlatnessBits.LoadedReplay
