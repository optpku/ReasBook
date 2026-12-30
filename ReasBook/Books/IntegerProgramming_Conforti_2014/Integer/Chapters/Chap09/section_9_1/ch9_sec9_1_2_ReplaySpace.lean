/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectLeaf

/-! Allocate the width used in the affine replay of (9.9). The first
pass transfers each input bit and writes a fixed number of markers.
The second restores the complete input. The width and the input length
are not arguments to the executing machine. -/
namespace FlatnessBits.ReplaySpace
open ReadDigits Polynomial

def entry : ℕ → ℕ
  | 0 => 0
  | i+1 => 7+i

def stamps : ℕ → Program
  | 0 => []
  | i+1 => stamps i ++ [.emit false (entry i)]

def program (j : ℕ) : Program :=
  [.pop false 3 1 2,.push true false (entry j),.push true true (entry j),
   .pop true 6 4 5,.push false false 3,.push false true 3,.halt] ++ stamps j

theorem size (j : ℕ) : (stamps j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [stamps,List.length_append,ih];rfl

theorem index {i j : ℕ} (h : i < j) :
    (program j)[entry (i+1)]? = some (.emit false (entry i)) := by
  have aux : (stamps j)[i]? = some (.emit false (entry i)) := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [stamps]
      by_cases he : i = j
      · subst i
        rw [List.getElem?_append_right (by rw [size]),size,Nat.sub_self];rfl
      · rw [List.getElem?_append_left (by rw [size];omega)]
        exact ih (by omega)
  unfold program
  rw [entry,List.getElem?_append_right (by change (7:ℕ) ≤ 7+i;omega)]
  simpa using aux

def markers (a : ℕ) : Bits := List.replicate a false

theorem stamp {i j : ℕ} (hi : i ≤ j) {xs r out ys : Bits} {f a : ℕ}
    (he : trace (program j) f ⟨0,xs,r,markers (a+i)⟩ = some (out,ys,f)) :
    trace (program j) (f+i) ⟨entry i,xs,r,markers a⟩ = some (out,ys,f+i) := by
  induction i generalizing a with
  | zero => exact he
  | succ i ih =>
    have h : trace (program j) (f+i) ⟨entry i,xs,r,false::markers a⟩ = some (out,ys,f+i) := by
      change trace (program j) (f+i) ⟨entry i,xs,r,markers (a+1)⟩ = _
      apply ih (by omega)
      rw [show a+1+i=a+(i+1) by omega];exact he
    rw [← Nat.add_assoc,trace]
    simp only [index hi,Option.bind_eq_bind,Option.bind_some,advance,h]
    rfl

private def tick (v : Option (Bits × Bits × ℕ)) := do
  let (o,ys,t) ← v
  return (o,ys,t+1)

theorem restore (j : ℕ) (xs r : Bits) (a : ℕ) :
    trace (program j) (2*r.length+2) ⟨3,xs,r,markers a⟩ =
      some (markers a,r.reverse ++ xs,2*r.length+2) := by
  induction r generalizing xs with
  | nil =>
    have h : trace (program j) 2 ⟨3,xs,[],markers a⟩ =
        some ((markers a).reverse,xs,2) := rfl
    simpa [markers] using h
  | cons b r ih =>
    have e : trace (program j) (2*r.length+2+2) ⟨3,xs,b::r,markers a⟩ =
        tick (tick (trace (program j) (2*r.length+2) ⟨3,b::xs,r,markers a⟩)) := by
      cases b <;> rfl
    rw [List.length_cons,show 2*(r.length+1)+2=2*r.length+2+2 by omega,e,ih,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    rfl

theorem transfer (j : ℕ) (xs r : Bits) (a : ℕ) :
    trace (program j) ((j+4)*xs.length+2*r.length+3) ⟨0,xs,r,markers a⟩ =
      some (markers (a+j*xs.length),r.reverse ++ xs,(j+4)*xs.length+2*r.length+3) := by
  induction xs generalizing r a with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,zero_add,add_zero,List.append_nil]
    have e : trace (program j) (2*r.length+3) ⟨0,[],r,markers a⟩ =
        tick (trace (program j) (2*r.length+2) ⟨3,[],r,markers a⟩) := rfl
    rw [e,restore,List.append_nil]
    rfl
  | cons b xs ih =>
    let f := (j+4)*xs.length+2*(b::r).length+3
    have e : trace (program j) (f+j+2) ⟨0,b::xs,r,markers a⟩ =
        tick (tick (trace (program j) (f+j) ⟨entry j,xs,b::r,markers a⟩)) := by
      cases b <;> rfl
    have h := stamp (le_refl j) (ih (b::r) (a+j))
    have eq : (j+4)*(b::xs).length+2*r.length+3 = f+j+2 := by
      unfold f
      rw [List.length_cons,List.length_cons,Nat.mul_succ]
      omega
    rw [eq,e,h,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.mul_succ,show a+j+j*xs.length=a+(j*xs.length+j) by omega]
    rfl

def ticks (j l : ℕ) := (j+4)*l+3

theorem exact_trace (j : ℕ) (xs : Bits) :
    trace (program j) (ticks j xs.length) ⟨0,xs,[],[]⟩ =
      some (markers (j*xs.length),xs,ticks j xs.length) := by
  simpa [ticks,markers] using transfer j xs [] 0

theorem instruction_count (j : ℕ) (xs : Bits) :
    run (program j) xs (ticks j xs.length) =
      some (markers (j*xs.length),ticks j xs.length) := by
  rw [run,← projection,exact_trace];rfl

noncomputable def solver (j : ℕ) : Solver := ⟨program j,C (j+4)*X+3⟩

theorem produces (j : ℕ) (xs : Bits) :
    (solver j).Produces xs (markers (j*xs.length)) := by
  refine ⟨ticks j xs.length,?_⟩
  simpa only [solver,eval_add,eval_mul,eval_C,eval_X,eval_ofNat,ticks] using
    instruction_count j xs

theorem terminates (j : ℕ) (xs : Bits) : TotalRun.Terminates (program j) ⟨0,xs,[],[]⟩ := by
  refine ⟨ticks j xs.length,?_⟩
  rw [← projection,exact_trace];rfl

def prepare (j : ℕ) (xs : Bits) :=
  FrameCursor.follow (program j) ⟨0,xs,[],[]⟩ (terminates j xs)

theorem prepared (j : ℕ) (xs : Bits) :
    prepare j xs = (markers (j*xs.length),xs,ticks j xs.length) :=
  FrameCursor.agrees _ (exact_trace j xs)

end FlatnessBits.ReplaySpace

namespace FlatnessBits.ReplaySpace
open LiftPath ReplayWords WideRows Polynomial
open ReplayPack (Valid)
variable {n k : ℕ}

/-- Both arguments of the reader are obtained from the preceding execution.
There is no second copy of the input supplied by the caller. -/
def data (k n : ℕ) (xs : Bits) : Option ((Fin n → Bits) × ℕ) := do
  let (r,ys,t) := prepare n.factorial xs
  let (z,tail,u) ← ReplayWords.read k r n ys
  let v ← TagReader.finish tail
  return (z,t+u+v)

def buffer (n : ℕ) (xs : Bits) := markers (n.factorial*xs.length)

theorem width (n : ℕ) (xs : Bits) : (buffer n xs).length = n.factorial*xs.length :=
  List.length_replicate

theorem fits (p : LiftPath.Path k n) (z : Fin k → ℤ) :
    (vector (p.apply z)).length ≤ (buffer n (input p z)).length := by
  rw [RestoreSize.vector_bits,width,ReplayWords.length,mul_left_comm]
  exact Nat.mul_le_mul_left _ (ReplayPack.fits p z)

theorem computation (p : LiftPath.Path k n) (z : Fin k → ℤ) :
    let r := buffer n (input p z)
    data k n (input p z) = some (words r (p.apply z),
      ticks n.factorial (input p z).length+cost r z p+2) := by
  let r := buffer n (input p z)
  have hr : ReplayWords.size p z ≤ r.length := by
    unfold r
    rw [width,ReplayWords.length]
    exact (show ReplayWords.size p z ≤ 2*ReplayWords.size p z by omega).trans
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos n))
  have he := execution p z r [] hr
  rw [List.append_nil] at he
  rw [data,prepared]
  change (do
    let (v,tail,t) ← ReplayWords.read k r n (input p z)
    let u ← TagReader.finish tail
    return (v,ticks n.factorial (input p z).length+t+u)) = _
  rw [he];rfl

theorem produced {xs : Bits} (h : Valid k n xs) : (data k n xs).isSome := by
  obtain ⟨p,z,rfl⟩ := h
  rw [computation];rfl

def fetch (k n : ℕ) (xs : Bits) (h : Valid k n xs) :=
  (data k n xs).get (produced h)

theorem fetched (p : LiftPath.Path k n) (z : Fin k → ℤ) (h : Valid k n (input p z)) :
    let r := buffer n (input p z)
    fetch k n (input p z) h = (words r (p.apply z),
      ticks n.factorial (input p z).length+cost r z p+2) :=
  Option.get_of_eq_some _ (computation p z)

theorem legal {xs : Bits} (h : Valid k n xs) : ReplayPack.Good (fetch k n xs h).1 := by
  obtain ⟨p,z,rfl⟩ := h
  rw [fetched]
  apply ReplayPack.good
  have he := fits p z
  rw [RestoreSize.vector_bits] at he
  omega

def replay (k n : ℕ) (xs : Bits) (h : Valid k n xs) : Bits × ℕ :=
  let a := fetch k n xs h
  let b := ReplayPack.write n a.1 (legal h)
  (b.1,a.2+b.2)

theorem same_cost (p : LiftPath.Path k n) (z : Fin k → ℤ) {r s : Bits} (h : r.length = s.length) :
    cost r z p = cost s z p := by
  induction p with
  | stop => simp only [cost,price,h]
  | step _ _ _ ih => simp only [cost,price,h,ih]

theorem same_data {xs : Bits} (h : Valid k n xs) :
    let a := fetch k n xs h
    let b := ReplayPack.fetch k n xs h
    a.1 = b.1 ∧ a.2+(ReplayPack.markers xs n.factorial).2 =
      b.2+ticks n.factorial xs.length := by
  obtain ⟨p,z,rfl⟩ := h
  dsimp only
  rw [fetched,ReplayPack.fetched]
  have e := (width n (input p z)).trans (ReplayPack.marker_cost _ _).1.symm
  simp only [words,e,same_cost p z e]
  refine ⟨True.intro,?_⟩
  omega

theorem comparison {xs : Bits} (h : Valid k n xs) :
    let a := replay k n xs h
    let b := ReplayPack.run k n xs h
    a.1 = b.1 ∧ a.2+(n.factorial*(n.factorial+1)*xs.length+3*n.factorial+2) =
      b.2+ticks n.factorial xs.length := by
  have eq : ∀ u v : Fin n → Bits, u = v → ∀ (hu : ReplayPack.Good u) (hv : ReplayPack.Good v),
      ReplayPack.write n u hu = ReplayPack.write n v hv := by
    rintro _ _ rfl _ _
    rfl
  obtain ⟨he,ht⟩ := same_data h
  rw [(ReplayPack.marker_cost _ _).2] at ht
  simp only [replay,ReplayPack.run,eq _ _ he (legal h) (ReplayPack.legal h)]
  refine ⟨True.intro,?_⟩
  omega

noncomputable def budget (n : ℕ) : Polynomial ℕ :=
  let q := C n.factorial * X
  C (n.factorial+4)*X+3+
    ((2*q+4)*X+C n*(C n*(C n*(8*q^2+11*q+3))))+2+
    (C n*(SignedOutput.bound.comp q+(4*q+3))+2)

theorem budget_eq (n l : ℕ) :
    (budget n).eval l+(n.factorial*(n.factorial+1)*l+3*n.factorial+2) =
      (ReplayPack.budget n).eval l+ticks n.factorial l := by
  simp only [budget,ReplayPack.budget,eval_add,eval_mul,eval_C,eval_X,eval_ofNat,ticks]
  omega

theorem paid {xs : Bits} (h : Valid k n xs) :
    ticks n.factorial xs.length ≤ (replay k n xs h).2 := by
  obtain ⟨p,z,rfl⟩ := h
  have e := congrArg Prod.snd (fetched p z ⟨p,z,rfl⟩)
  simp only [replay] at *
  omega

theorem certified (p : LiftPath.Path k n) (z : Fin k → ℤ)
    (h : Valid k n (input p z)) :
    ∃ t, replay k n (input p z) h = (vector (p.apply z),t) ∧
      (vector (p.apply z)).length < t ∧ t ≤ (budget n).eval (input p z).length := by
  obtain ⟨t,ht,_,hb⟩ := ReplayPack.certified p z h
  obtain ⟨ha,hc⟩ := comparison h
  rw [ht] at ha hc
  have hd := budget_eq n (input p z).length
  have he := fits p z
  rw [width] at he
  have hu := paid h
  rw [ticks,Nat.add_mul] at hu
  simp only at ha hc
  refine ⟨(replay k n (input p z) h).2,Prod.ext ha rfl,?_,?_⟩ <;> omega

end FlatnessBits.ReplaySpace

namespace FlatnessBits.ReplaySpace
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

def setupCost (k l : ℕ) := k.factorial*(k.factorial+1)*l+3*k.factorial+2

theorem comparison_scan {xs : Bits} (h : Valid k xs) :
    let a := scan k xs h
    let b := DirectLeaf.scan k xs h
    a.1 = b.1 ∧
      match TagReader.tag (DirectLeaf.read k xs h).1 with
      | some (true,ys,_) => a.2+setupCost k ys.length = b.2+ticks k.factorial ys.length
      | _ => a.2 = b.2 := by
  have hc : ∀ (ys : Bits) (hy : ReplayPack.Valid 0 k ys),
      (tagged k ys hy).1 = (DirectLeaf.recover k ys hy).1 ∧
      (tagged k ys hy).2+setupCost k ys.length =
        (DirectLeaf.recover k ys hy).2+ticks k.factorial ys.length := by
    intro ys hy
    obtain ⟨he,ht⟩ := comparison hy
    simp only [tagged,DirectLeaf.recover,he,setupCost]
    exact ⟨True.intro,by omega⟩
  simp only [scan,DirectLeaf.scan]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [he] at hu <;> cases hu
  · obtain ⟨_,_,_,hu,_⟩ := DirectLeaf.lawful h
    rw [he] at hu
    contradiction
  · simp [he]
  · rename_i ys u
    obtain ⟨heq,ht⟩ := hc ys (DirectLeaf.legal he)
    simp only [he,heq]
    exact ⟨True.intro,by omega⟩

theorem path_read (rs : Queue k) (h : Valid k (encode rs)) :
    (DirectLeaf.read k _ h).1 = pathWord rs := by
  obtain ⟨t,he,_⟩ := extracted_path rs
  exact congrArg Prod.fst (TotalRun.agrees (DirectLeaf.terminates h) he)

theorem overhead (k l : ℕ) :
    ticks k.factorial l ≤ setupCost k l + 3*l := by
  have hm := Nat.le_mul_of_pos_left (k.factorial*l) (Nat.factorial_pos k)
  rw [← Nat.mul_assoc] at hm
  have hl := Nat.le_mul_of_pos_left l (Nat.factorial_pos k)
  rw [ticks,setupCost,Nat.add_mul,Nat.mul_succ,Nat.add_mul]
  have := Nat.factorial_pos k
  omega

theorem margin (rs : Queue k) (h : Valid k (encode rs)) :
    ∃ u, FrameCursor.scan k (encode rs) h = some ((RawRecord.scan k (encode rs) h).1,u) ∧
      (RawRecord.scan k (encode rs) h).2+(pathWord rs).length ≤ 16*u := by
  induction rs with
  | nil =>
    change ∃ u, FrameCursor.scan k [] h = some ((RawRecord.scan k [] h).1,u) ∧
      (RawRecord.scan k [] h).2+1 ≤ 16*u
    rw [FrameCursor.end_scan,RawRecord.absent (RawRecord.nil h)]
    exact ⟨3,rfl,by decide⟩
  | cons r rs ih =>
    have hh : (record r).length ≤ FrameCursor.charge r := by
      have := FrameCursor.record_paid r
      unfold FrameCursor.charge
      omega
    rw [pathWord]
    by_cases hz : r.s.n = 0
    · obtain ⟨i,hi,_,hb⟩ := hit r hz
      have he := from_trace (ys:=some (Retained.left r (encode rs))) h (hi (encode rs))
      rw [if_pos hz,found he,recovered r rs hz,FrameCursor.stop r rs h hz]
      rw [record,List.length_append,List.length_append,ResidualFrame.length] at hh
      exact ⟨_,rfl,by simp only [List.length_cons];omega⟩
    · obtain ⟨u,hu,hb⟩ := ih ⟨rs,rfl⟩
      obtain ⟨i,hi,he⟩ := scan_skip r rs h hz
      rw [if_neg hz,FrameCursor.skip r rs h hz,hu,he]
      exact ⟨_,rfl,by simp only;omega⟩

theorem leaner (rs : Queue k) (h : Valid k (encode rs)) :
    let a := scan k (encode rs) h
    let b := RawRecord.scan k (encode rs) h
    a.1 = b.1 ∧ a.2 ≤ b.2+(pathWord rs).length := by
  obtain ⟨he,ht⟩ := comparison_scan h
  rw [path_read rs h] at ht
  dsimp only
  rcases DirectLeaf.split_queue rs with hp | ⟨a,r,b,rfl,hp,hz⟩
  · obtain ⟨i,_,hi⟩ := DirectLeaf.missed rs hp
    obtain ⟨j,hj,_⟩ := extracted_path rs
    have hw := (Prod.mk.inj (run_unique hj hi)).1
    obtain ⟨t,hg,ho⟩ := DirectLeaf.absent rs hp h
    rw [hw,TagReader.tag_cons,hg] at ht
    rw [hg] at he
    rw [ho,hw]
    exact ⟨he,ht.le⟩
  · obtain ⟨i,_,hi⟩ := DirectLeaf.paired a r hp hz
    obtain ⟨j,hj,_⟩ := extracted_path (a ++ r::b)
    have hw := (Prod.mk.inj (run_unique hj (hi b).2)).1
    obtain ⟨t,_,_,hg⟩ := DirectLeaf.first a r hp hz
    obtain ⟨hd,ho⟩ := hg b h
    rw [hw,TagReader.tag_cons,hd] at ht
    rw [hd] at he
    rw [ho,hw]
    have hm := overhead k (ResidualPath.encode r.path).length
    exact ⟨he,by simp only [List.length_cons] at ht ⊢;omega⟩

theorem scaled (rs : Queue k) (h : Valid k (encode rs)) :
    ∃ u, FrameCursor.scan k (encode rs) h = some ((scan k (encode rs) h).1,u) ∧
      (scan k (encode rs) h).2 ≤ 16*u := by
  obtain ⟨u,he,hb⟩ := margin rs h
  obtain ⟨hy,ht⟩ := leaner rs h
  exact ⟨u,by rw [hy];exact he,ht.trans hb⟩

end FlatnessBits.ReplaySpace

namespace FlatnessBits.ReplaySpace
open Polynomial BranchTape LiftPath ResidualStorage RawRecord
open PackedLeaf (Valid)
variable {k : ℕ}

/-- On a hit the machine has not even read the frame of the selected
record. The remaining stack can be arbitrary, including a truncated frame. -/
theorem prefix_only (before : Queue k) (r : Residual k)
    (hp : ∀ p ∈ before, 0 < p.s.n) (hz : r.s.n = 0) :
    ∃ t, t ≤ 16*((encode before).length+r.s.encode.length)+4*r.path.size+2 ∧
      ∀ tail : Bits, run (linked k)
        (encode before ++ (r.s.encode ++ (ResidualPath.encode r.path ++ tail))) t =
          some (true::ResidualPath.encode r.path,t) := by
  induction before with
  | nil =>
    obtain ⟨c,hc,_,hb⟩ := system_skip true r.s r.path.dimension
    refine ⟨2+4*r.path.size+c,by simp only [encode];omega,?_⟩
    intro tail
    have he := hc (ResidualPath.encode r.path ++ tail)
    rw [show exit true k r.s.n = 25 by simp [exit,hz]] at he
    have aux : ∀ n (p : LiftPath.Path n k), n = 0 →
        execute (linked k) (2+4*p.size) ⟨25,ResidualPath.encode p ++ tail,[],[]⟩ =
          some (true::ResidualPath.encode p,2+4*p.size) := by
      rintro _ p rfl;exact copied p tail
    exact he.run (preserves k) (aux _ r.path hz)
  | cons p ps ih =>
    obtain ⟨i,hi,he⟩ := ih (List.forall_mem_cons.mp hp).2
    obtain ⟨c,hc,_,hb⟩ := discard_record p (Nat.ne_of_gt (hp p List.mem_cons_self))
    rw [show encode (p::ps) = record p ++ encode ps from rfl,List.length_append]
    refine ⟨i+c,by omega,?_⟩
    intro tail
    rw [List.append_assoc]
    exact (hc _).run (preserves k) (he tail)

theorem from_read {xs ys : Bits} {h : Valid k xs} {t : ℕ}
    (he : DirectLeaf.read k xs h = (true::ys,t)) (hy : ReplayPack.Valid 0 k ys) :
    scan k xs h = (some (tagged k ys hy).1,t+1+(tagged k ys hy).2) := by
  unfold scan
  dsimp only
  split <;> rename_i hu <;> rw [he] at hu <;>
    simp only [TagReader.tag_cons,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at hu
  all_goals simp_all

def replaceFrame (r : Residual k) (e : Option Bits) : Residual k := ⟨r.s,e,r.path⟩

theorem terminal {n : ℕ} (p : LiftPath.Path n k) (hz : n = 0) :
    ∃ u, tagged k (ResidualPath.encode p) (DirectLeaf.args p hz) =
        (PackedLeaf.tag (p.apply 0),u) ∧
      (PackedLeaf.tag (p.apply 0)).length < u ∧
      u+(PackedLeaf.tag (p.apply 0)).length ≤
        4*(budget k).eval (ResidualPath.encode p).length+4 := by
  subst n
  obtain ⟨u,hu,hl,hb⟩ := certified p 0 ⟨p,0,rfl⟩
  have he : replay 0 k (ResidualPath.encode p) (DirectLeaf.args p rfl) =
      (vector (p.apply 0),u) := by
    suffices ∀ xs, xs = ReplayWords.input p 0 → ∀ h, replay 0 k xs h =
        (vector (p.apply 0),u) from this _ (DirectLeaf.empty_input p).symm _
    rintro _ rfl _
    exact hu
  rw [DirectLeaf.empty_input] at hb
  rw [tagged,he]
  simp only [RoutineRun.attached,List.singleton_append,List.length_cons,List.length_nil,
    PackedLeaf.tag,TapeReplay.encode,Option.elim_some]
  exact ⟨_,rfl,by omega,by omega⟩

theorem first (before : Queue k) (r : Residual k)
    (hp : ∀ p ∈ before, 0 < p.s.n) (hz : r.s.n = 0) :
    let z := PackedLeaf.tag (r.path.apply 0)
    let l := (ResidualPath.encode r.path).length
    ∃ t, z.length < t ∧
      t+z.length ≤ 16*((encode before).length+r.s.encode.length)+2*l+
        4*(budget k).eval l+7 ∧
      ∀ (e : Option Bits) (after : Queue k)
        (h : Valid k (encode (before ++ replaceFrame r e::after))),
        scan k _ h = (some z,t) := by
  obtain ⟨i,hi,he⟩ := prefix_only before r hp hz
  obtain ⟨u,hu,hl,hb⟩ := terminal r.path hz
  dsimp only
  refine ⟨i+1+u,by omega,?_,?_⟩
  · have := ResidualPath.length r.path
    omega
  intro e after h
  have hw : encode (before ++ replaceFrame r e::after) =
      encode before ++ (r.s.encode ++
        (ResidualPath.encode r.path ++ (ResidualFrame.pack e ++ encode after))) := by
    simp only [encode,List.flatMap_append,List.flatMap_cons,record,replaceFrame,List.append_assoc]
  have hg : DirectLeaf.read k _ h = (true::ResidualPath.encode r.path,i) := by
    apply TotalRun.agrees _ (f:=i)
    rw [hw]
    exact he _
  rw [from_read hg (DirectLeaf.args r.path hz),hu]

noncomputable def limit (k : ℕ) : Polynomial ℕ := 16*X+4*budget k+7

theorem negative (rs : Queue k) (hp : ∀ p ∈ rs, 0 < p.s.n) (h : Valid k (encode rs)) :
    ∃ t, scan k _ h = (none,t) ∧ (encode rs).length < t ∧ t ≤ 16*(encode rs).length+4 := by
  obtain ⟨t,ho,hn⟩ := DirectLeaf.missed rs hp
  have hd : DirectLeaf.read k _ h = _ := TotalRun.agrees _ hn
  have hx := from_trace (ys:=none) h ho
  obtain ⟨u,hu,hl,hb⟩ := extracted rs h
  rw [hx] at hu
  obtain ⟨he,rfl⟩ := Prod.mk.inj hu
  rw [← he] at hl hb
  simp only [Option.getD_none,List.length_nil] at hl hb
  obtain ⟨hy,ht⟩ := comparison_scan h
  rw [hd,TagReader.tag_cons,DirectLeaf.no_hit hd] at ht
  rw [DirectLeaf.no_hit hd] at hy
  exact ⟨_,Prod.ext hy ht,by omega,by omega⟩

theorem local_bound (rs : Queue k) (h : Valid k (encode rs)) :
    let a := scan k (encode rs) h
    a.1.elim 0 List.length < a.2 ∧
    a.2 + a.1.elim 0 List.length ≤ (limit k).eval (DirectLeaf.consumed rs) := by
  simp only [limit,eval_add,eval_mul,eval_ofNat,eval_X]
  rcases DirectLeaf.split_queue rs with hp | ⟨a,r,b,rfl,hp,hz⟩
  · obtain ⟨t,ht,hl,hb⟩ := negative rs hp h
    rw [ht,DirectLeaf.consumed_all rs hp]
    simp only [Option.elim_none]
    omega
  · obtain ⟨t,hl,hb,hh⟩ := first a r hp hz
    have he : scan k (encode (a ++ r::b)) h = (some (PackedLeaf.tag (r.path.apply 0)),t) :=
      hh r.ellipsoid b h
    rw [he,DirectLeaf.consumed_first a r b hp hz]
    simp only [Option.elim_some]
    have hm := evalMono (budget k) (Nat.le_add_left
      (ResidualPath.encode r.path).length ((encode a).length+r.s.encode.length))
    omega

theorem correspondence (rs : Queue k) (h : Valid k (encode rs)) :
    ∃ z u t, FrontierFinish.run rs = some (z,u) ∧
      scan k (encode rs) h = (z.map PackedLeaf.tag,t) ∧
      t + (z.map PackedLeaf.tag).elim 0 List.length ≤ (limit k).eval (DirectLeaf.consumed rs) := by
  obtain ⟨z,u,t,hr,hs,_⟩ := FrameCursor.scan_cost rs h
  obtain ⟨v,hv,_⟩ := scaled rs h
  have he := (Prod.mk.inj (Option.some.inj (hv.symm.trans hs))).1
  have hb := (local_bound rs h).2
  rw [he] at hb
  exact ⟨z,u,_,hr,Prod.ext he rfl,hb⟩

theorem feasible (rs : Queue k) (hr : ∀ r ∈ rs, r.ready) (h : Valid k (encode rs)) :
    ∃ z t, scan k (encode rs) h = (z.map PackedLeaf.tag,t) ∧
      (match z with
       | none => ∀ r ∈ rs, 0 < r.s.n
       | some x => x ∈ FrontierFinish.region rs) ∧
      t + (z.map PackedLeaf.tag).elim 0 List.length ≤ (limit k).eval (DirectLeaf.consumed rs) := by
  obtain ⟨_,hf⟩ := FrontierFinish.certified k
  obtain ⟨z,u,he,hz,_⟩ := hf rs hr
  obtain ⟨y,v,t,hy,ht,hb⟩ := correspondence rs h
  rw [he] at hy
  cases hy
  exact ⟨_,_,ht,hz,hb⟩

end FlatnessBits.ReplaySpace
