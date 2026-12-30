/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RawRecord

namespace FlatnessBits.RawRecord
open LiftPath ResidualStorage QueuePathWriter Retained
variable {k : ℕ}

theorem skips_len (k j : ℕ) : (skips k j).length = 3*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [skips,List.length_append,ih,show (skipCell k j).length = 3 from rfl,Nat.mul_succ]

theorem scan_len (k : ℕ) : (code true k).length ≤ base (k+1) + 3*(k^3+1) := by
  have h := FrameCursor.cubic k
  simp only [code,extra,if_true,List.length_append,skips_len,pre_len]
  omega

theorem get_skip {i j : ℕ} (hi : i ≤ PathSlice.count 0 k) {op : Instr}
    (h : (skipCell k i)[j]? = some op) : (code true k)[jump k (i+1)+j]? = some op := by
  have H : ∀ a, i < a → (skips k a)[3*i+j]? = some op := by
    intro a ha
    induction ha with
    | refl => rw [skips,← skips_len k i];exact offset h
    | step _ ih => rw [skips];exact grow ih
  rw [code,extra,if_pos rfl,jump,Nat.add_assoc,← pre_len true k]
  exact offset (H _ (Nat.lt_succ_of_le hi))

theorem discard {i : ℕ} (hi : i ≤ PathSlice.count 0 k) (b : Bool) (xs tail : Bits) :
    Steps (code true k) ⟨jump k (i+1),b::(field xs ++ (false::tail)),[],[]⟩
      ⟨jump k i,tail,[],[]⟩ (2*xs.length+2) := by
  let a := jump k (i+1)
  have he := skip_nat (p:=code true k) (a:=a+1) (d:=jump k i)
    (get_skip hi (j:=1) rfl) (get_skip hi (j:=2) rfl) xs tail []
  cases b <;> exact step (i := .pop false 0 (a+1) (a+1)) (get_skip hi (j:=0) rfl) rfl he

theorem discard_fields (zs : List ℤ) (h : zs.length ≤ PathSlice.count 0 k)
    (ys : Bits) :
    Steps (code true k) ⟨jump k (zs.length+1),zs.flatMap integer ++ ys,[],[]⟩
      ⟨jump k 1,ys,[],[]⟩ (zs.flatMap integer).length := by
  induction zs with
  | nil => exact stop
  | cons z zs ih =>
    rw [List.length_cons] at h
    rw [List.flatMap_cons,List.append_assoc,List.length_append,List.length_cons]
    refine join ?_ (ih (by omega))
    rw [integer,List.cons_append,List.length_cons,natural_length,← Nat.size_eq_bits_len,
      natural,List.append_assoc,List.singleton_append]
    exact discard h _ _ _

theorem discard_frame (e : Option Bits) (tail : Bits) :
    Steps (code true k) ⟨jump k 1,ResidualFrame.pack e ++ tail,[],[]⟩
      ⟨0,tail,[],[]⟩ (ResidualFrame.pack e).length := by
  rw [ResidualFrame.length,ResidualFrame.pack,List.cons_append]
  have hd : e.elim 0 List.length = (e.getD []).length := by cases e <;> rfl
  rw [hd,FramePair.frame_eq,List.append_assoc,List.singleton_append]
  exact discard (Nat.zero_le _) _ _ _

theorem discard_path (r : Residual k) (tail : Bits) (hn : r.s.n ≠ 0) :
    Steps (code true k) ⟨exit true k r.s.n,left r tail,[],[]⟩
        ⟨0,tail,[],[]⟩ ((ResidualPath.encode r.path).length+(ResidualFrame.pack r.ellipsoid).length) := by
  have hl : (QueuePathWriter.fields r.path).length ≤ PathSlice.count 0 k := by
    rw [PathSlice.number];exact FrameCursor.cap _ _
  rw [exit,if_pos rfl,if_neg hn,left,← PathSlice.number r.path,← QueuePathWriter.data]
  exact join (discard_fields _ hl _) (discard_frame _ _)

theorem discard_record (r : Residual k) (hn : r.s.n ≠ 0) :
    ∃ t, (∀ tail, Steps (code true k) ⟨0,record r ++ tail,[],[]⟩ ⟨0,tail,[],[]⟩ t) ∧
      (record r).length ≤ t ∧ t ≤ 16*(record r).length := by
  obtain ⟨c,hc,hl,hu⟩ := system_skip true r.s r.path.dimension
  refine ⟨c+((ResidualPath.encode r.path).length+(ResidualFrame.pack r.ellipsoid).length),?_,?_⟩
  · intro tail
    rw [record,List.append_assoc,List.append_assoc]
    exact join (hc _) (discard_path r tail hn)
  · rw [record,List.length_append,List.length_append];omega

end FlatnessBits.RawRecord

namespace FlatnessBits.RawRecord
open LiftPath BranchTape ResidualStorage ReadDigits Retained Polynomial
variable {k : ℕ}

/-- A hit leaves the path, the frame, and all unvisited records on the left.
The output port carries just the hit bit. -/
def locate : Queue k → Option Bits
  | [] => none
  | r::rs => if r.s.n = 0 then some (left r (encode rs)) else locate rs

def search (k : ℕ) (xs : Bits) (t : ℕ) := trace (code true k) t ⟨0,xs,[],[]⟩

theorem miss (k : ℕ) : search k [] 3 = some ([false],[],3) := rfl

theorem hit (r : Residual k) (hz : r.s.n = 0) :
    ∃ t, (∀ tail, search k (record r ++ tail) t = some ([true],left r tail,t)) ∧
      r.s.encode.length < t ∧ t ≤ 16*r.s.encode.length+2 := by
  obtain ⟨c,hc,hl,hu⟩ := system_skip true r.s r.path.dimension
  refine ⟨2+c,?_,by omega,by omega⟩
  intro tail
  have he : exit true k r.s.n = 25 := by simp [exit,hz]
  have h := hc (left r tail)
  rw [he] at h
  rw [search,record,List.append_assoc,List.append_assoc]
  exact h (keep _) (f:=2) (c:=2) rfl

theorem find (rs : Queue k) :
    ∃ t, search k (encode rs) t =
        some ([(locate rs).isSome],(locate rs).getD [],t) ∧
      (encode rs).length < t + ((locate rs).getD []).length ∧
      t + 16*((locate rs).getD []).length ≤ 16*(encode rs).length+3 := by
  induction rs with
  | nil => exact ⟨3,miss k,by simp [locate,encode],by simp [locate,encode]⟩
  | cons r rs ih =>
    rw [show encode (r::rs) = record r ++ encode rs from rfl,locate]
    by_cases hz : r.s.n = 0
    · rw [if_pos hz]
      obtain ⟨t,ht,hl,hu⟩ := hit r hz
      refine ⟨t,ht _,?_⟩
      simp only [Option.getD_some,left,record,List.length_append]
      omega
    · rw [if_neg hz]
      obtain ⟨c,hc,hl,hu⟩ := discard_record r hz
      obtain ⟨t,ht,hb,he⟩ := ih
      refine ⟨t+c,hc _ (keep _) ht,?_⟩
      rw [List.length_append];omega

noncomputable def detector (k : ℕ) : Solver := ⟨code true k,16*X+3⟩

theorem bit (rs : Queue k) :
    ∃ t, FlatnessBits.run (detector k).code (encode rs)
      ((detector k).bound.eval (encode rs).length) = some ([(locate rs).isSome],t) ∧
      t + 16*((locate rs).getD []).length ≤ 16*(encode rs).length+3 := by
  obtain ⟨t,ht,_,hu⟩ := find rs
  have h : FlatnessBits.run (code true k) (encode rs) t = some ([(locate rs).isSome],t) := by
    unfold search at ht
    rw [FlatnessBits.run,← ReadDigits.projection,ht];rfl
  refine ⟨t,run_mono h ?_,hu⟩
  simp only [detector,eval_add,eval_mul,eval_ofNat,eval_X]
  omega

theorem exists_leaf (rs : Queue k) :
    (locate rs).isSome = true ↔ ∃ r ∈ rs, r.s.n = 0 := by
  induction rs with
  | nil => simp [locate]
  | cons r rs ih =>
    by_cases h : r.s.n = 0 <;> simp [locate,h,ih]

end FlatnessBits.RawRecord

namespace FlatnessBits.RawRecord
open LiftPath BranchTape ResidualStorage Retained
open PackedLeaf (Valid empty_vector)
variable {k : ℕ}

theorem ready {xs : Bits} (h : Valid k xs) :
    TotalRun.Terminates (code true k) ⟨0,xs,[],[]⟩ := by
  obtain ⟨rs,rfl⟩ := h
  obtain ⟨t,ht,_⟩ := find rs
  unfold search at ht
  exact ⟨t,by rw [← ReadDigits.projection,ht];rfl⟩

def probe (k : ℕ) (xs : Bits) (h : Valid k xs) : Option Bits × ℕ :=
  let (bs,ys,t) := FrameCursor.follow _ _ (ready h)
  (if bs.headD false then some ys else none,t)

theorem from_trace {xs : Bits} (h : Valid k xs) {ys : Option Bits} {t : ℕ}
    (he : search k xs t = some ([ys.isSome],ys.getD [],t)) :
    probe k xs h = (ys,t) := by
  unfold search at he
  rw [probe,FrameCursor.agrees _ he]
  cases ys <;> rfl

theorem extracted (rs : Queue k) (h : Valid k (encode rs)) :
    ∃ t, probe k (encode rs) h = (locate rs,t) ∧
      (encode rs).length < t + ((locate rs).getD []).length ∧
      t + 16*((locate rs).getD []).length ≤ 16*(encode rs).length+3 := by
  obtain ⟨t,ht,hb⟩ := find rs
  exact ⟨t,from_trace h ht,hb⟩

theorem nil (h : Valid k []) : probe k [] h = (none,3) :=
  from_trace (ys:=none) h (miss k)

theorem stop_at (r : Residual k) (rs : Queue k) (h : Valid k (encode (r::rs))) (hz : r.s.n = 0) :
    ∃ i, probe k (encode (r::rs)) h = (some (left r (encode rs)),i) ∧
      i ≤ 16*(record r).length := by
  obtain ⟨t,ht,_,hb⟩ := hit r hz
  refine ⟨t,from_trace (ys:=some (left r (encode rs))) h (ht _),?_⟩
  rw [record,List.length_append,List.length_append,ResidualFrame.length];omega

theorem skip (r : Residual k) (rs : Queue k) (h : Valid k (encode (r::rs))) (hn : r.s.n ≠ 0) :
    ∃ i, (record r).length ≤ i ∧ i ≤ 16*(record r).length ∧
      probe k (encode (r::rs)) h =
        let v := probe k (encode rs) ⟨rs,rfl⟩
        (v.1,v.2+i) := by
  obtain ⟨t,ht,_⟩ := find rs
  obtain ⟨c,hc,hl,hu⟩ := discard_record r hn
  refine ⟨c,hl,hu,?_⟩
  rw [from_trace (ys:=locate rs) ⟨rs,rfl⟩ ht]
  exact from_trace (ys:=locate rs) h (hc _ (keep _) ht)

theorem path_ok {xs ys : Bits} {t : ℕ} {h : Valid k xs}
    (he : probe k xs h = (some ys,t)) : PathSlice.Valid 0 k ys [] := by
  obtain ⟨rs,rfl⟩ := h
  obtain ⟨u,hu,hbounds⟩ := extracted rs ⟨rs,rfl⟩
  have g : locate rs = some ys := (Prod.mk.inj (hu.symm.trans he)).1
  clear he hu hbounds
  induction rs with
  | nil => cases g
  | cons r rs ih =>
    rw [locate] at g
    split at g
    · rename_i hz
      cases g
      have aux : ∀ (n : ℕ) (p : LiftPath.Path n k), n = 0 → ∀ tail : Bits,
          PathSlice.Valid 0 k (ResidualPath.encode p ++ tail) [] := by
        rintro _ p rfl tail
        exact ⟨p,tail,0,rfl,rfl⟩
      exact aux _ r.path hz _
    · exact ih g

def recover (k : ℕ) (ys : Bits) (hy : PathSlice.Valid 0 k ys []) :=
  let a := PathSlice.replay 0 k ys [] hy
  let b := RoutineRun.attach [false] a.1
  (b.1,a.2+b.2)

def scan (k : ℕ) (xs : Bits) (h : Valid k xs) : Option Bits × ℕ :=
  match he : probe k xs h with
  | (none,t) => (none,t)
  | (some ys,t) =>
    let w := recover k ys (path_ok he)
    (some w.1,t+w.2)

theorem found {xs ys : Bits} {t : ℕ} {h : Valid k xs}
    (he : probe k xs h = (some ys,t)) :
    scan k xs h = (some (recover k ys (path_ok he)).1,t+(recover k ys (path_ok he)).2) := by
  rw [scan]
  split <;> rename_i e <;> rw [he] at e <;> cases e
  rfl

theorem absent {xs : Bits} {t : ℕ} {h : Valid k xs}
    (he : probe k xs h = (none,t)) : scan k xs h = (none,t) := by
  rw [scan]
  split <;> rename_i e <;> rw [he] at e <;> cases e
  rfl

end FlatnessBits.RawRecord

namespace FlatnessBits.RawRecord
open LiftPath BranchTape ResidualStorage Retained
open PackedLeaf (Valid empty_vector)
variable {k : ℕ}

theorem recovered (r : Residual k) (rs : Queue k) (hz : r.s.n = 0)
    (h : PathSlice.Valid 0 k (left r (encode rs)) []) :
    recover k (left r (encode rs)) h =
      PackedPoint.solve r (saved r (encode rs)) [] ⟨0,empty_vector r hz⟩ := by
  have aux : ∀ (n : ℕ) (ys : Bits) (hn : n = 0)
      (hn' : PathSlice.Valid n k ys []) (h0 : PathSlice.Valid 0 k ys []),
      PathSlice.replay 0 k ys [] h0 = PathSlice.replay n k ys [] hn' := by
    rintro n ys rfl _ _;rfl
  rw [recover,PackedPoint.solve,aux _ (left r (encode rs)) hz (PackedPoint.ready r (saved r (encode rs))
    (show PackedPoint.Valid r [] from ⟨0,empty_vector r hz⟩)) h]
  rfl

theorem scan_skip (r : Residual k) (rs : Queue k) (h : Valid k (encode (r::rs))) (hn : r.s.n ≠ 0) :
    ∃ i, i ≤ 16*(record r).length ∧
      scan k (encode (r::rs)) h =
        let v := scan k (encode rs) ⟨rs,rfl⟩
        (v.1,i+v.2) := by
  obtain ⟨i,_,hi,hp⟩ := skip r rs h hn
  refine ⟨i,hi,?_⟩
  rcases he : probe k (encode rs) ⟨rs,rfl⟩ with ⟨_ | ys,t⟩
  · rw [he] at hp
    rw [absent hp,absent he,Nat.add_comm]
  · rw [he] at hp
    rw [found hp,found he]
    simp only
    congr 1
    omega

theorem comparison (rs : Queue k) (h : Valid k (encode rs)) :
    ∃ u, FrameCursor.scan k (encode rs) h = some ((scan k (encode rs) h).1,u) ∧
      (scan k (encode rs) h).2 ≤ 16*u := by
  induction rs with
  | nil =>
    change ∃ u, FrameCursor.scan k [] h = some ((scan k [] h).1,u) ∧ (scan k [] h).2 ≤ 16*u
    rw [FrameCursor.end_scan,absent (nil h)]
    exact ⟨3,rfl,by decide⟩
  | cons r rs ih =>
    have hh : (record r).length ≤ FrameCursor.charge r := by
      have := FrameCursor.record_paid r
      unfold FrameCursor.charge
      omega
    by_cases hz : r.s.n = 0
    · obtain ⟨i,he,hi⟩ := stop_at r rs h hz
      rw [found he,recovered r rs hz,FrameCursor.stop r rs h hz]
      exact ⟨_,rfl,by simp only;omega⟩
    · obtain ⟨u,hu,hb⟩ := ih ⟨rs,rfl⟩
      obtain ⟨i,hi,he⟩ := scan_skip r rs h hz
      rw [FrameCursor.skip r rs h hz,hu,he]
      exact ⟨_,rfl,by simp only;omega⟩

end FlatnessBits.RawRecord

namespace FlatnessBits.RawRecord
open LiftPath BranchTape ResidualStorage Stream Polynomial
variable {k : ℕ}

theorem Steps.run {p q : Program} {s u : Config} {n f : ℕ} {out : Bits}
    (h : Steps p s u n) (hk : Keeps p q) (he : execute q f u = some (out,f)) :
    execute q (f+n) s = some (out,f+n) := by
  rw [← ReadDigits.projection] at he ⊢
  obtain ⟨⟨a,ys,t⟩,ha,e⟩ := Option.map_eq_some_iff.mp he
  cases e
  rw [h hk ha];rfl

def redirect (a : ℕ) : Instr → Instr
  | .emit true _ => .emit true a
  | i => i

def prefixCode (k : ℕ) := (code true k).map (redirect (code true k).length)
def echo (k : ℕ) := repeatB SwapField.echo (PathSlice.count 0 k)
def linked (k : ℕ) := prefixCode k ++ echo k (prefixCode k).length ++ [.halt]

theorem preserves (k : ℕ) : Keeps (code true k) (linked k) := by
  intro j i hj hi
  apply grow
  apply grow
  rw [prefixCode,List.getElem?_map,hj]
  cases i <;> first | rfl | contradiction

theorem copied (p : LiftPath.Path 0 k) (tail : Bits) :
    execute (linked k) (2+4*p.size) ⟨25,ResidualPath.encode p ++ tail,[],[]⟩ =
      some (true::ResidualPath.encode p,2+4*p.size) := by
  have h (z : ℤ) : Reads SwapField.echo (integer z) (integer z) :=
    (copy_bit _).seq (copy_nat _)
  have he := mapReads h (QueuePathWriter.fields p)
  rw [PathSlice.number,QueuePathWriter.data] at he
  let pre := prefixCode k
  let blk := echo k pre.length
  have stop : execute (linked k) 1 (state (pre.length+blk.length) tail
      ([true] ++ ResidualPath.encode p)) = some (true::ResidualPath.encode p,1) := by
    have ha : (linked k)[pre.length+blk.length]? = some .halt := by
      rw [← List.length_append];exact offset (j:=0) rfl
    simp only [execute,state,ha,Option.bind_eq_bind,Option.bind_some,advance,List.reverse_reverse]
    rfl
  have hh := he pre [.halt] tail [true] _ 1 1 stop
  rw [ResidualPath.length,show 1+2*p.size+2*p.size = 1+4*p.size by omega] at hh
  have hk : (linked k)[25]? = some (.emit true pre.length) := by
    simp only [pre,prefixCode,List.length_map]
    exact grow (grow (by rw [prefixCode,List.getElem?_map];rfl))
  rw [show 2+4*p.size = 1+4*p.size+1 by omega,execute]
  simp only [hk,Option.bind_eq_bind,Option.bind_some,advance]
  change (do let y ← execute (linked k) (1+4*p.size)
               (state pre.length (ResidualPath.encode p ++ tail) [true])
             pure (y.1,y.2+1)) = _
  change execute (linked k) _ _ = _ at hh
  rw [hh];rfl

end FlatnessBits.RawRecord

namespace FlatnessBits.RawRecord
open LiftPath BranchTape ResidualStorage Polynomial
variable {k : ℕ}

def pathWord : Queue k → Bits
  | [] => [false]
  | r::rs => if r.s.n = 0 then true::ResidualPath.encode r.path else pathWord rs

theorem extracted_path (rs : Queue k) :
    ∃ t, run (linked k) (encode rs) t = some (pathWord rs,t) ∧
      t ≤ 16*(encode rs).length+3 := by
  induction rs with
  | nil =>
    have e : (linked k)[0]? = some (.pop false 23 3 1) := preserves k rfl True.intro
    have hf : (linked k)[23]? = some (.emit false 24) := by
      exact grow (grow (by rw [prefixCode,List.getElem?_map];rfl))
    have hg : (linked k)[24]? = some .halt := preserves k rfl True.intro
    refine ⟨3,?_,by omega⟩
    change execute (linked k) 3 ⟨0,[],[],[]⟩ = some ([false],3)
    simp [execute,e,hf,hg,advance]
  | cons r rs ih =>
    rw [show encode (r::rs) = record r ++ encode rs from rfl,pathWord]
    by_cases hz : r.s.n = 0
    · rw [if_pos hz]
      obtain ⟨c,hc,_,hb⟩ := system_skip true r.s r.path.dimension
      have he := hc (Retained.left r (encode rs))
      rw [show exit true k r.s.n = 25 by simp [exit,hz]] at he
      have aux : ∀ n (p : LiftPath.Path n k), n = 0 → ∀ tail,
          execute (linked k) (2+4*p.size) ⟨25,ResidualPath.encode p ++ tail,[],[]⟩ =
            some (true::ResidualPath.encode p,2+4*p.size) := by
        rintro _ p rfl tail;exact copied p tail
      refine ⟨2+4*r.path.size+c,?_,?_⟩
      · rw [record,List.append_assoc,List.append_assoc]
        exact he.run (preserves k) (aux _ r.path hz _)
      · rw [record,List.length_append,List.length_append,List.length_append,ResidualPath.length]
        omega
    · rw [if_neg hz]
      obtain ⟨c,hc,_,hb⟩ := discard_record r hz
      obtain ⟨t,ht,hu⟩ := ih
      exact ⟨t+c,(hc _).run (preserves k) ht,by rw [List.length_append];omega⟩

noncomputable def pathSolver (k : ℕ) : Solver := ⟨linked k,16*X+3⟩

theorem path_produces (rs : Queue k) :
    (pathSolver k).Produces (encode rs) (pathWord rs) := by
  obtain ⟨t,ht,hb⟩ := extracted_path rs
  refine ⟨t,run_mono ht ?_⟩
  simpa only [pathSolver,eval_add,eval_mul,eval_ofNat,eval_X] using hb

end FlatnessBits.RawRecord
