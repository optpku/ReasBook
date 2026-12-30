/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PathCursor

/-! One program consumes the affine path and then unframes the ellipsoid.
The entry address is chosen from the two dimensions. The loop on each
integer drops the sign, the digit tags, and the intervening payload bits. -/
namespace FlatnessBits.FrameCursor
open ReadDigits Binary LiftPath
variable {k n : ℕ}

def entry : ℕ → ℕ
  | 0 => 0
  | i+1 => 8+3*i

def block (i : ℕ) : Program :=
  [.pop false (entry (i+1)) (entry (i+1)+1) (entry (i+1)+1),
   .pop false (entry (i+1)) (entry i) (entry (i+1)+2),
   .pop false (entry (i+1)) (entry (i+1)+1) (entry (i+1)+1)]

def program : ℕ → Program
  | 0 => ReadDigits.code
  | i+1 => program i ++ block i

theorem length (i : ℕ) : (program i).length = 8+3*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [program,List.length_append,ih,show (block i).length=3 by rfl];omega

theorem extend (p q : Program) (f : ℕ) (s : Config) {z : Bits × Bits × ℕ}
    (he : trace p f s = some z) : trace (p++q) f s = some z := by
  induction f generalizing s z with
  | zero => contradiction
  | succ f ih =>
    rw [trace] at he ⊢
    cases hi : p[s.pc]? with
    | none => simp [hi] at he
    | some i =>
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).choose,hi]
      rw [hi] at he
      simp only [Option.bind_eq_bind,Option.bind_some] at he ⊢
      cases ha : advance s i with
      | none => rwa [ha] at he
      | some u =>
        rw [ha] at he
        cases ht : trace p f u with
        | none => simp [ht] at he
        | some w => simpa only [ht,ih _ ht] using he

def state (a : ℕ) (xs : Bits) : Config := ⟨a,xs,[],[]⟩

theorem drop_nat (i a : ℕ) (tail bs ys : Bits) (t f : ℕ)
    (he : trace (program (i+1)) f (state (entry i) tail) = some (bs,ys,t)) :
    trace (program (i+1)) (f+(natural a).length)
        (state (entry (i+1)+1) (natural a ++ tail)) =
      some (bs,ys,t+(natural a).length) := by
  have h1 : (program (i+1))[entry (i+1)+1]? =
      some (.pop false (entry (i+1)) (entry i) (entry (i+1)+2)) := by
    rw [program,List.getElem?_append_right (by rw [length,entry];omega),length,entry,
      Nat.add_sub_cancel_left];rfl
  have h2 : (program (i+1))[entry (i+1)+2]? =
      some (.pop false (entry (i+1)) (entry (i+1)+1) (entry (i+1)+1)) := by
    rw [program,List.getElem?_append_right (by rw [length,entry];omega),length,entry,
      Nat.add_sub_cancel_left];rfl
  induction a using Nat.binaryRec' with
  | zero =>
    have eq : natural 0 = [false] := rfl
    rw [eq]
    simp only [state] at he
    simp [state,trace,h1,advance,he]
  | bit b a h ih =>
    rw [show natural (Nat.bit b a) = true::b::natural a by
      simp [natural,Nat.bits_append_bit a b h]]
    simp only [state] at ih
    cases b <;> simp [state,trace,h1,h2,advance,ih] <;> omega

end FlatnessBits.FrameCursor

namespace FlatnessBits.FrameCursor
open ReadDigits Binary LiftPath
variable {k n : ℕ}

theorem chain (zs : List ℤ) (tail bs ys : Bits) (t f : ℕ)
    (he : trace ReadDigits.code f (state 0 tail) = some (bs,ys,t)) :
    trace (program zs.length) (f+(zs.flatMap integer).length)
        (state (entry zs.length) (zs.flatMap integer ++ tail)) =
      some (bs,ys,t+(zs.flatMap integer).length) := by
  induction zs with
  | nil => exact he
  | cons z zs ih =>
    let i := zs.length
    have hh := extend _ (block i) _ _ ih
    have g := drop_nat i z.natAbs _ _ _ _ _ hh
    have h0 : (program (i+1))[entry (i+1)]? =
        some (.pop false (entry (i+1)) (entry (i+1)+1) (entry (i+1)+1)) := by
      rw [program,List.getElem?_append_right (by rw [length,entry]),length,entry,Nat.sub_self];rfl
    rw [List.length_cons,List.flatMap_cons,List.length_append,List.append_assoc,integer,
      List.length_cons,List.cons_append]
    have ar (j a b : ℕ) : j+(a+1+b) = j+b+a+1 := by omega
    rw [ar,ar t]
    simp [state] at g
    generalize decide (z < 0) = b
    unfold i at h0 g
    cases b <;> simp [state,trace,h0,advance,g]

def word (e : Option Bits) := e.isSome :: e.getD []

def debit (p : LiftPath.Path k n) (e : Option Bits) :=
  3*e.elim 0 List.length + 4 + 2*p.size

theorem suffix (e : Option Bits) (tail : Bits) :
    trace ReadDigits.code (3*e.elim 0 List.length+4)
      (state 0 (ResidualFrame.pack e ++ tail)) =
      some (word e,tail,3*e.elim 0 List.length+4) := by
  let a := e.getD []
  have ha : e.elim 0 List.length = a.length := by cases e <;> rfl
  have h := ResidualFrame.payload a tail [e.isSome] _ le_rfl
  rw [ha,ResidualFrame.pack,List.cons_append]
  change trace ReadDigits.code (3*a.length+2+1+1)
    (state 0 (e.isSome :: (frame a ++ tail))) = some (e.isSome::a,tail,_)
  generalize e.isSome = b at h ⊢
  cases b <;> simp [state,trace,ReadDigits.code,advance] at h ⊢ <;> rw [h] <;> rfl

theorem machine (p : LiftPath.Path k n) (e : Option Bits) (tail : Bits) :
    trace (program (PathSlice.count k n)) (debit p e)
      (state (entry (PathSlice.count k n))
        (ResidualPath.encode p ++ (ResidualFrame.pack e ++ tail))) =
      some (word e,tail,debit p e) := by
  have h := chain (QueuePathWriter.fields p) _ _ _ _ _ (suffix e tail)
  rw [PathSlice.number,QueuePathWriter.data,ResidualPath.length] at h
  exact h

end FlatnessBits.FrameCursor

namespace FlatnessBits.FrameCursor
open ReadDigits TotalRun LiftPath
variable {p : Program} {s u : Config} {i : Instr}

theorem within (h : Terminates p s) (he : p[s.pc]? = none) : False := by
  obtain ⟨_ | f, hf⟩ := h
  · contradiction
  · simp [execute, he] at hf

theorem later (h : Terminates p s) (hi : p[s.pc]? = some i)
    (ha : advance s i = some u) : Terminates p u := by
  obtain ⟨_ | f, hf⟩ := h
  · contradiction
  · refine ⟨f, ?_⟩
    cases he : execute p f u <;> simp_all [execute]

def walk (p : Program) (s : Config) (h : Terminates p s) (acc : ℕ) : Bits × Bits × ℕ :=
  match hi : p[s.pc]? with
  | none => (within h hi).elim
  | some i =>
    match ha : advance s i with
    | none => (s.written.reverse, s.left, acc + 1)
    | some u => walk p u (later h hi ha) (acc + 1)
termination_by rank h
decreasing_by exact decrease h hi ha _

def follow (p : Program) (s : Config) (h : Terminates p s) : Bits × Bits × ℕ :=
  walk p s h 0

theorem accumulated {f : ℕ} {y ys : Bits} {t : ℕ} (h : Terminates p s)
    (he : trace p f s = some (y, ys, t)) (acc : ℕ) : walk p s h acc = (y, ys, acc + t) := by
  induction f generalizing s t acc with
  | zero => contradiction
  | succ f ih =>
    rw [walk]
    split
    · rename_i hbad
      exact (within h hbad).elim
    · rename_i inst hi
      split
      · rename_i ha
        simp only [trace, hi, Option.bind_eq_bind, Option.bind_some, ha,
          Option.some.injEq, Prod.mk.injEq] at he
        rw [← he.1, ← he.2.1, ← he.2.2]
      · rename_i u ha
        cases hd : trace p f u with
        | none => simp [trace, hi, ha, hd] at he
        | some z =>
          obtain ⟨out, rest, cost⟩ := z
          simp only [trace, hi, Option.bind_eq_bind, Option.bind_some, ha, hd,
            Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          rw [ih (later h hi ha) hd, Nat.add_assoc, Nat.add_comm 1]

theorem agrees {f : ℕ} {y ys : Bits} {t : ℕ} (h : Terminates p s)
    (he : trace p f s = some (y,ys,t)) : FrameCursor.follow p s h = (y,ys,t) := by
  simpa only [FrameCursor.follow,Nat.zero_add] using accumulated h he 0

def Valid (k n : ℕ) (xs : Bits) :=
  ∃ (p : LiftPath.Path k n) (e : Option Bits) (tail : Bits),
    xs = ResidualPath.encode p ++ (ResidualFrame.pack e ++ tail)

theorem halts {k n : ℕ} {xs : Bits} (h : Valid k n xs) :
    Terminates (program (PathSlice.count k n)) (state (entry (PathSlice.count k n)) xs) := by
  obtain ⟨p,e,tail,rfl⟩ := h
  exact ⟨debit p e,by rw [← projection,machine];rfl⟩

def run (k n : ℕ) (xs : Bits) (h : Valid k n xs) : Option Bits × Bits × ℕ :=
  let (zs,tail,t) := FrameCursor.follow _ _ (halts h)
  (if zs.headD false then some zs.tail else none,tail,t)

theorem written {k n : ℕ} (p : LiftPath.Path k n) (e : Option Bits) (tail : Bits)
    (h : Valid k n (ResidualPath.encode p ++ (ResidualFrame.pack e ++ tail))) :
    run k n (ResidualPath.encode p ++ (ResidualFrame.pack e ++ tail)) h =
      (e,tail,debit p e) := by
  rw [run,FrameCursor.agrees _ (machine p e tail)]
  cases e <;> rfl

end FlatnessBits.FrameCursor

namespace FlatnessBits.FrameCursor
open ReadDigits TotalRun LiftPath
variable {k n : ℕ}

/-- The same instruction table serves every residual dimension. -/
theorem cap (k n : ℕ) : PathSlice.count k n ≤ PathSlice.count 0 n := by
  induction n with
  | zero => exact le_rfl
  | succ j ih =>
    rw [PathSlice.count,PathSlice.count,if_neg (Nat.succ_ne_zero _).symm]
    split <;> omega

theorem cubic (n : ℕ) : PathSlice.count 0 n ≤ n^3 := by
  induction n with
  | zero => simp [PathSlice.count]
  | succ j ih =>
    rw [PathSlice.count,if_neg (Nat.succ_ne_zero _).symm]
    nlinarith [Nat.zero_le (j^2)]

def table (n : ℕ) := program (PathSlice.count 0 n)

theorem size (n : ℕ) : (table n).length ≤ 8 + 3*n^3 := by
  rw [table,length]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (cubic n)) _

theorem enters (k n : ℕ) : entry (PathSlice.count k n) < (table n).length := by
  have h := cap k n
  rw [table,length]
  cases e : PathSlice.count k n <;> rw [entry] <;> omega

theorem grow {s : Config} {f : ℕ} {z : Bits × Bits × ℕ} {a b : ℕ} (h : a ≤ b)
    (he : trace (program a) f s = some z) : trace (program b) f s = some z := by
  induction h with
  | refl => exact he
  | step _ ih => exact extend _ _ _ _ ih

theorem uniform (p : LiftPath.Path k n) (e : Option Bits) (tail : Bits) :
    trace (table n) (debit p e)
      (state (entry (PathSlice.count k n))
        (ResidualPath.encode p ++ (ResidualFrame.pack e ++ tail))) =
      some (word e,tail,debit p e) :=
  grow (cap k n) (machine p e tail)

theorem ready {xs : Bits} (h : Valid k n xs) :
    Terminates (table n) (state (entry (PathSlice.count k n)) xs) := by
  obtain ⟨p,e,tail,rfl⟩ := h
  exact ⟨debit p e,by rw [← projection,uniform];rfl⟩

def fixed (k n : ℕ) (xs : Bits) (h : Valid k n xs) : Option Bits × Bits × ℕ :=
  let (zs,tail,t) := FrameCursor.follow _ _ (ready h)
  (if zs.headD false then some zs.tail else none,tail,t)

theorem fixed_eq : @fixed = @FrameCursor.run := by
  funext k n xs h
  obtain ⟨p,e,tail,rfl⟩ := h
  rw [written,fixed,FrameCursor.agrees _ (uniform p e tail)]
  cases e <;> rfl

end FlatnessBits.FrameCursor

namespace FlatnessBits.FrameCursor
open LiftPath BranchTape ResidualStorage
open PathCursor (View view)
variable {k : ℕ}

def Prefix (k : ℕ) (xs : Bits) := ∃ (r : Residual k) (tail : Bits), xs = record r ++ tail

theorem starts {xs : Bits} (h : Prefix k xs) : MarkerPrefix.Starts k xs := by
  obtain ⟨r,tail,rfl⟩ := h
  exact MarkerPrefix.starts r tail

theorem framed {xs : Bits} (h : Prefix k xs) :
    let z := DirectHeader.result k xs (starts h)
    Valid z.1.width k z.2.1 := by
  obtain ⟨r,tail,rfl⟩ := h
  simp only [record,List.append_assoc,DirectHeader.result_spec r.s _ r.path.dimension]
  exact ⟨r.path,r.ellipsoid,tail,rfl⟩

def read (k : ℕ) (xs : Bits) (h : Prefix k xs) : View × Bits × ℕ :=
  let z := DirectHeader.result k xs (starts h)
  let v := fixed z.1.width k z.2.1 (framed h)
  (⟨z.1,v.1,z.2.1⟩,v.2.1,z.2.2 + v.2.2)

def cost (r : Residual k) := MarkerHeader.cost r.s + debit r.path r.ellipsoid

theorem exact (r : Residual k) (tail : Bits) (h : Prefix k (record r ++ tail)) :
    read k (record r ++ tail) h = (view r tail,tail,cost r) := by
  have hw : (FieldSystem.payload r.s).width = r.s.n := rfl
  simp only [read,fixed_eq,record,List.append_assoc,DirectHeader.result_spec r.s _ r.path.dimension,hw,
    written,cost,view,Retained.left]

def saving (r : Residual k) := r.path.size + PathSlice.count r.s.n k

theorem cost_eq (r : Residual k) : cost r + saving r = PackedAccounting.cost r := by
  unfold cost saving debit PackedAccounting.cost
  omega

theorem record_bound (r : Residual k) : cost r ≤ 15*(record r).length := by
  have h := PackedAccounting.cost_bound r
  have e := cost_eq r
  omega

end FlatnessBits.FrameCursor

namespace FlatnessBits.FrameCursor
open LiftPath BranchTape ResidualStorage Retained
open PackedLeaf (zero overhead detects empty_vector tag short)
open PathCursor (View view point)
variable {k : ℕ}

def charge (r : Residual k) := 4+cost r+overhead r.s

theorem charge_eq (r : Residual k) : charge r + saving r = PackedLeaf.charge r := by
  unfold charge PackedLeaf.charge
  have := cost_eq r
  omega

theorem bound (r : Residual k) : charge r ≤ 24*(record r).length :=
  (Nat.le_add_right _ (saving r)).trans ((charge_eq r).le.trans (PackedLeaf.bound r))

theorem from_probe {xs ys : Bits} {u : ℕ} (h : PackedLeaf.Valid k xs)
    (e : LiveGuard.probe xs = (false,ys,u)) : Prefix k ys := by
  obtain ⟨rs,rfl⟩ := h
  rw [LiveGuard.probe_eq] at e
  have he := (Prod.mk.inj (Prod.mk.inj e).2).1
  rw [← he]
  cases rs with
  | nil => cases e
  | cons r rs => exact ⟨r,encode rs,rfl⟩

def fetch (k : ℕ) (xs : Bits) (h : PackedLeaf.Valid k xs) : Option (Option (View × Bits × Bool) × ℕ) :=
  match e : LiveGuard.probe xs with
  | (true,_,t) => some (none,t)
  | (false,ys,t) => do
    let (b,u) ← zero ys
    let (r,tail,v) := read k ys (from_probe h e)
    return (some (r,tail,b),t+v+u)

theorem nil (h : PackedLeaf.Valid k []) : fetch k [] h = some (none,3) := rfl

theorem fetched (r : Residual k) (rs : Queue k) (h : PackedLeaf.Valid k (encode (r::rs))) :
    fetch k (encode (r::rs)) h =
      some (some (view r (encode rs),encode rs,decide (r.s.n = 0)),charge r) := by
  have hn : encode (r::rs) ≠ [] := nonempty r (encode rs)
  have e : LiveGuard.probe (encode (r::rs)) = (false,encode (r::rs),4) := by
    rw [LiveGuard.probe_eq,if_neg hn];simp [hn]
  have z : zero (encode (r::rs)) = some (decide (r.s.n = 0),overhead r.s) := by
    change zero (record r ++ encode rs) = _
    rw [record,List.append_assoc,List.append_assoc]
    exact detects _ _
  have a : ∀ hh : Prefix k (encode (r::rs)),
      read k _ hh = (view r (encode rs),encode rs,cost r) :=
    fun hh ↦ FrameCursor.exact r (encode rs) hh
  rw [fetch]
  split <;> rename_i he <;> rw [e] at he <;> cases he
  simp only [z,a,Option.bind_eq_bind,Option.bind_some,Option.pure_def,charge]


theorem parsed {xs tail : Bits} {v : View} {b : Bool} {u : ℕ} {h : PackedLeaf.Valid k xs}
    (e : fetch k xs h = some (some (v,tail,b),u)) :
    PackedLeaf.Valid k tail ∧ tail.length < xs.length ∧
      (b = true → PathSlice.Valid v.body.width k v.raw []) := by
  obtain ⟨rs,rfl⟩ := h
  cases rs with
  | nil => cases e
  | cons r rs =>
    rw [fetched] at e
    cases e
    refine ⟨⟨rs,rfl⟩,?_,?_⟩
    · have hp : 0 < (record r).length := List.length_pos_iff.mpr (by
        simpa using nonempty r [])
      change _ < (record r ++ encode rs).length
      rw [List.length_append];omega
    · intro hz
      exact ⟨r.path,ResidualFrame.pack r.ellipsoid ++ encode rs,0,rfl,
        PackedLeaf.empty_vector r (of_decide_eq_true hz)⟩

def scan (k : ℕ) (xs : Bits) (h : PackedLeaf.Valid k xs) : Option (Option Bits × ℕ) :=
  match e : fetch k xs h with
  | none => none
  | some (none,t) => some (none,t)
  | some (some (v,_,true),u) =>
    let w := point k v [] ((parsed e).2.2 rfl)
    some (some w.1,u+w.2)
  | some (some (_,tail,false),u) => do
    let (z,t) ← scan k tail (parsed e).1
    return (z,u+t)
termination_by xs.length
decreasing_by exact (parsed e).2.1

theorem end_scan (h : PackedLeaf.Valid k []) : scan k [] h = some (none,3) := by rw [scan];rfl

theorem skip (r : Residual k) (rs : Queue k) (h : PackedLeaf.Valid k (encode (r::rs))) (hn : r.s.n ≠ 0) :
    scan k (encode (r::rs)) h =
      (scan k (encode rs) ⟨rs,rfl⟩).map fun y ↦ (y.1,charge r+y.2) := by
  have g := fetched r rs h
  rw [decide_eq_false hn] at g
  rw [scan]
  split <;> rename_i he <;> rw [g] at he <;> cases he
  cases scan k (encode rs) ⟨rs,rfl⟩ <;> rfl

theorem stop (r : Residual k) (rs : Queue k) (h : PackedLeaf.Valid k (encode (r::rs))) (hz : r.s.n = 0) :
    scan k (encode (r::rs)) h =
      let w := PackedPoint.solve r (saved r (encode rs)) [] ⟨0,empty_vector r hz⟩
      some (some w.1,charge r+w.2) := by
  have g := fetched r rs h
  rw [decide_eq_true hz] at g
  rw [scan]
  split <;> rename_i he <;> rw [g] at he <;> cases he
  rfl

open Polynomial

theorem recovered (r : Residual k) (rs : Queue k) (h : PackedLeaf.Valid k (encode (r::rs)))
    (hz : r.s.n = 0) :
    ∃ t, scan k (encode (r::rs)) h = some (some (tag (r.path.apply 0)),charge r+t) ∧
      (tag (r.path.apply 0)).length < t ∧ t ≤ (PackedPoint.limit k).eval r.costSize := by
  obtain ⟨t,ht,hl,hb⟩ := PackedPoint.certified r (saved r (encode rs)) 0 (PackedPoint.legal _ _)
  have go : ∀ xs : Bits, xs = vector (0 : Fin r.s.n → ℤ) → ∀ hh : PackedPoint.Valid r xs,
      PackedPoint.solve r (saved r (encode rs)) xs hh = (tag (r.path.apply 0),t) := by
    intro xs hx;subst xs;exact fun _ ↦ ht
  rw [← empty_vector r hz,List.length_nil,Nat.add_zero] at hb
  refine ⟨t,?_,hl,(Nat.le_add_right _ _).trans hb⟩
  rw [stop r rs h hz,go _ (empty_vector r hz)]

theorem scan_cost (rs : Queue k) (h : PackedLeaf.Valid k (encode rs)) :
    ∃ z u t, FrontierFinish.run rs = some (z,u) ∧
      scan k (encode rs) h = some (z.map tag,t) ∧ short z t ∧
      t ≤ 24*(encode rs).length+3+(PackedPoint.limit k).eval (storage rs) := by
  induction rs with
  | nil =>
    refine ⟨none,0,3,rfl,end_scan h,?_,by omega⟩
    intro z e;cases e
  | cons r rs ih =>
    have hb := bound r
    have hl : (encode (r::rs)).length = (record r).length+(encode rs).length := List.length_append
    rw [hl,cons]
    by_cases hz : r.s.n = 0
    · obtain ⟨w,hw,hw',_⟩ := r.path.exact 0
      obtain ⟨t,ht,hs,hb'⟩ := recovered r rs h hz
      refine ⟨some (r.path.apply 0),w.ticks,charge r+t,?_,ht,?_,?_⟩
      · simp [FrontierFinish.run,hz,hw,hw']
      · intro z e;cases e;exact hs.trans_le (Nat.le_add_left _ _)
      · have := hb'.trans (evalMono _ (show r.costSize ≤ r.costSize+storage rs+1 by omega))
        omega
    · obtain ⟨z,u,t,hu,ht,hs,hb'⟩ := ih ⟨rs,rfl⟩
      refine ⟨z,u,charge r+t,?_,?_,?_,?_⟩
      · rw [FrontierFinish.run,if_neg hz,hu]
      · rw [skip r rs h hz,ht];rfl
      · intro v e;exact (hs v e).trans_le (Nat.le_add_left _ _)
      · have := evalMono (PackedPoint.limit k) (show storage rs ≤ r.costSize+storage rs+1 by omega)
        omega

end FlatnessBits.FrameCursor

namespace FlatnessBits.FrameCursor
open LiftPath BranchTape ResidualStorage PathCursor
variable {k : ℕ}

def discount : Queue k → ℕ
  | [] => 0
  | r::rs => saving r + if r.s.n = 0 then 0 else discount rs

theorem priced (rs : Queue k) (h : PackedLeaf.Valid k (encode rs)) :
    PathCursor.scan k (encode rs) h =
      (scan k (encode rs) h).map fun a ↦ (a.1,a.2+discount rs) := by
  rw [PathCursor.scan_eq]
  induction rs with
  | nil =>
    change PackedLeaf.scan k [] _ = (scan k [] _).map _
    rw [PackedLeaf.end_scan,end_scan]; rfl
  | cons r rs ih =>
    by_cases hz : r.s.n = 0
    · rw [PackedLeaf.stop r rs h hz,stop r rs h hz,discount,if_pos hz,← charge_eq]
      simp only [Option.map_some,Nat.add_zero]
      congr 2
      omega
    · rw [PackedLeaf.skip r rs h hz,skip r rs h hz,discount,if_neg hz,← charge_eq,ih]
      cases scan k (encode rs) ⟨rs,rfl⟩ with
      | none => rfl
      | some v => simp only [Option.map_some];congr 2;omega

def Saves {α : Type} (a b : Option (α × ℕ)) := ∃ d : ℕ, b = a.map fun x ↦ (x.1,x.2+d)

theorem same {α : Type} (a : Option (α × ℕ)) : Saves a a := by
  refine ⟨0,?_⟩
  cases a <;> rfl

theorem shift {α β : Type} {a b : Option (α × ℕ)} (h : Saves a b) (f : α → β) (u : ℕ) :
    Saves (a.map fun z ↦ (f z.1,u+z.2)) (b.map fun z ↦ (f z.1,u+z.2)) := by
  obtain ⟨d,rfl⟩ := h
  refine ⟨d,?_⟩
  cases a <;> simp [Nat.add_assoc]

theorem paid {α : Type} {a b : Option (α × ℕ)} {x : α} {t : ℕ} (h : Saves a b)
    (he : a = some (x,t)) : ∃ u, b = some (x,u) ∧ t ≤ u := by
  obtain ⟨d,rfl⟩ := h
  exact ⟨t+d,by rw [he];rfl,Nat.le_add_right _ _⟩

theorem transfer {α : Type} {a b : Option (α × ℕ)} {x : α} {t : ℕ} (h : Saves a b)
    (he : b = some (x,t)) : ∃ u, a = some (x,u) ∧ u ≤ t := by
  obtain ⟨d,rfl⟩ := h
  obtain ⟨⟨y,u⟩,hy,hr⟩ := Option.map_eq_some_iff.mp he
  cases hr
  exact ⟨u,hy,Nat.le_add_right _ _⟩

theorem cheaper (xs : Bits) (h : PackedLeaf.Valid k xs) :
    Saves (scan k xs h) (PathCursor.scan k xs h) := by
  obtain ⟨rs,rfl⟩ := h
  exact ⟨discount rs,priced rs _⟩

end FlatnessBits.FrameCursor

namespace FlatnessBits.FrameCursor
open LiftPath BranchTape SystemReader
open PathCursor (Active View answer point Legal legal body_ok prefix_ok)
variable {k : ℕ}

def batch (k : ℕ) (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :=
  let a := PathCursor.emit k s xs h rs
  (scan k a.1 (PathCursor.valid s xs h rs)).map fun b ↦ (PackedLeaf.package a.1 b.1,a.2+b.2)

theorem batch_cost (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :
    Saves (batch k s xs h rs) (PathCursor.batch k s xs h rs) :=
  shift (cheaper _ (PathCursor.valid s xs h rs)) (PackedLeaf.package _) _

def direction (k : ℕ) (s : Input) (raw : Bits) (h : PathSlice.Starts s.n k raw)
    (xs : Bits) : Option (Sum Bits Bits × ℕ) := do
  let (d,tail,u) ← ReadSystem.many CompactSigned.int s.n xs
  let v ← TagReader.finish tail
  let (rs,t) ← PathCarry.children s d
  return ← (batch k s raw h rs).map fun z ↦ (z.1,u+v+t+z.2)

theorem direction_cost (s : Input) (raw : Bits) (h : PathSlice.Starts s.n k raw) (xs : Bits) :
    Saves (direction k s raw h xs) (PathCursor.direction k s raw h xs) := by
  rw [direction,PathCursor.direction]
  rcases ReadSystem.many CompactSigned.int s.n xs with _ | ⟨d,tail,u⟩
  · exact same none
  simp only [Option.bind_eq_bind,Option.bind_some]
  cases TagReader.finish tail with
  | none => exact same none
  | some v =>
    simp only [Option.bind_some]
    rcases PathCarry.children s d with _ | ⟨rs,t⟩
    · exact same none
    simp only [Option.bind_some]
    have e := shift (batch_cost s raw h rs) id (u+v+t)
    cases ha : batch k s raw h rs <;> cases hb : PathCursor.batch k s raw h rs <;>
      simp only [ha,hb,Option.map_none,Option.map_some,Option.bind_none,Option.bind_some,
        Option.pure_def,id_eq] at e ⊢ <;> exact e

def branch (k : ℕ) (v : View) (h : Active k v) (xs : Bits) :=
  direction k (FieldSystem.pack v.body (body_ok h)) v.raw (prefix_ok h) xs

def dispatch (k : ℕ) (v : View) (h : Active k v) (xs : Bits) (hl : Legal k v xs) :
    Option (Sum Bits Bits × ℕ) :=
  match e : TagReader.tag xs with
  | none => none
  | some (false,bs,t) =>
    let w := point k v bs (hl bs t e)
    some (.inl w.1,t+w.2)
  | some (true,bs,t) => (branch k v h bs).map fun y ↦ (y.1,t+y.2)

theorem dispatch_cost (v : View) (h : Active k v) (xs : Bits) (hl : Legal k v xs) :
    Saves (dispatch k v h xs hl) (PathCursor.dispatch k v h xs hl) := by
  rw [dispatch,PathCursor.dispatch]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [he] at hu <;> cases hu
  · exact same _
  · exact same _
  · exact shift (direction_cost _ _ (prefix_ok h) _) id _

def visit (k : ℕ) (v : View) (h : Active k v) : Option (Sum Bits Bits × ℕ) :=
  match e : answer k v h with
  | none => none
  | some (xs,t) => (dispatch k v h xs (legal h e)).map fun a ↦ (a.1,t+a.2)

theorem visit_cost (v : View) (h : Active k v) :
    Saves (visit k v h) (PathCursor.visit k v h) := by
  rw [visit,PathCursor.visit]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [he] at hu <;> cases hu
  · exact same _
  · exact shift (dispatch_cost _ h _ (legal h he)) id _

end FlatnessBits.FrameCursor

namespace FlatnessBits.FrameCursor
open LiftPath BranchTape ResidualStorage
open MarkerQueue (Packet packet Live)
open PathCursor (View Active view)
open BatchLoop (Action)
variable {k : ℕ}

theorem present {p : Packet k} (hn : p.val ≠ []) : Prefix k p.val := by
  obtain ⟨xs,rs,rfl,hl⟩ := p
  cases rs with
  | nil => exact (hn rfl).elim
  | cons r rs => exact ⟨r,encode rs,rfl⟩

theorem head (p : Packet k) (hn : p.val ≠ []) :
    let a := read k p.val (present hn)
    ∃ r : Residual k, a.1 = view r a.2.1 ∧ MarkerQueue.Head r a.2.1 := by
  obtain ⟨xs,rs,rfl,hl⟩ := p
  cases rs with
  | nil => exact (hn rfl).elim
  | cons r rs =>
    have e : ∀ h : Prefix k (encode (r::rs)), read k _ h =
        (view r (encode rs),encode rs,cost r) := fun h ↦ FrameCursor.exact r (encode rs) h
    simp only [e]
    exact ⟨r,rfl,rs,rfl,hl⟩

def Good (k : ℕ) (v : View) (tail : Bits) :=
  ∃ r : Residual k, v = view r tail ∧ MarkerQueue.Head r tail

theorem active {v : View} {tail : Bits} (h : Good k v tail) : Active k v := by
  obtain ⟨r,rfl,hh⟩ := h
  exact ⟨r,tail,rfl,MarkerQueue.active hh⟩

theorem live_next {v : View} {tail ts : Bits} {t : ℕ} (h : Good k v tail)
    (he : visit k v (active h) = some (.inr ts,t)) :
    Live k (WireJoin.push ts tail).1 := by
  obtain ⟨u,hu,_⟩ := paid (visit_cost v _) he
  obtain ⟨r,rfl,hh⟩ := h
  rw [PathCursor.visit_eq r tail _ (MarkerQueue.active hh)] at hu
  exact BatchLoop.next_live hh (Retained.saved r tail) hu

def move (k : ℕ) (v : View) (tail : Bits) (i : ℕ) (h : Good k v tail) :
    Option (Action k × ℕ) :=
  match hu : visit k v (active h) with
  | none => none
  | some (.inl z,t) => some (.found z,i+t)
  | some (.inr ts,t) =>
    let w := WireJoin.push ts tail
    some (.next ⟨w.1,live_next h hu⟩,i+t+w.2)

def step (p : Packet k) (hn : p.val ≠ []) :=
  let a := read k p.val (present hn)
  move k a.1 a.2.1 a.2.2 (head p hn)

theorem step_cost (p : Packet k) (hn : p.val ≠ []) :
    Saves (step p hn) (PathCursor.step p hn) := by
  obtain ⟨xs,rs,rfl,hl⟩ := p
  cases rs with
  | nil => exact (hn rfl).elim
  | cons r rs =>
    change (packet (r::rs) hl).val ≠ [] at hn
    change Saves (step (packet (r::rs) hl) hn) (PathCursor.step (packet (r::rs) hl) hn)
    have e : PathCursor.read k (packet (r::rs) hl).val (MarkerQueue.starts hn) = _ :=
      PathCursor.exact r (encode rs) (MarkerQueue.starts hn)
    have g : ∀ h : Prefix k (packet (r::rs) hl).val, read k _ h =
        (view r (encode rs),encode rs,cost r) := fun h ↦ FrameCursor.exact r (encode rs) h
    simp only [step,g]
    rw [PathCursor.step]
    split <;> rename_i he <;> rw [e] at he <;> cases he
    obtain ⟨d,hd⟩ := visit_cost (view r (encode rs)) (k:=k) ⟨r,_,rfl,hl r List.mem_cons_self⟩
    refine ⟨saving r+d,?_⟩
    rw [move]
    symm
    split <;> rename_i ha <;> split <;> rename_i hb <;>
      rw [hd,ha] at hb <;> cases hb
    all_goals first | rfl | (simp only [Option.map_some,← cost_eq];congr 2;omega)

end FlatnessBits.FrameCursor

namespace FlatnessBits.FrameCursor
open LiftPath BranchTape ResidualStorage
open MarkerQueue (Packet packet Live)
open BatchLoop (Action)
open LiveGuard (probe restored measure)
variable {k : ℕ}

def perform (p : Packet k) (xs : Bits) (he : xs = p.val) (hn : p.val ≠ []) :
    Option (Action k × ℕ) :=
  step ⟨xs,by rw [he];exact p.property⟩ (by change xs ≠ [];rwa [he])

theorem perform_cost (p : Packet k) (xs : Bits) (he : xs = p.val) (hn : p.val ≠ []) :
    Saves (perform p xs he hn) (PathCursor.perform p xs he hn) := by
  subst xs
  exact step_cost p hn

def tick (p : Packet k) : Option (Option (Action k) × ℕ) :=
  match h : probe p.val with
  | (true,_,t) => some (none,t)
  | (false,xs,t) =>
    let a := restored p h
    (perform p xs a.1 a.2).map fun y ↦ (some y.1,t+y.2)

theorem tick_cost (p : Packet k) : Saves (tick p) (PathCursor.tick p) := by
  rw [tick,PathCursor.tick]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [he] at hu <;> cases hu
  · exact same _
  · exact shift (perform_cost p _ (restored p he).1 (restored p he).2) some _

theorem descends {p q : Packet k} {t : ℕ}
    (h : tick p = some (some (.next q),t)) : measure q < measure p := by
  obtain ⟨_,he,_⟩ := paid (tick_cost p) h
  exact PathCursor.descends he

def loop (p : Packet k) : Option (Bits × ℕ) :=
  match _ht : tick p with
  | none => none
  | some (none,t) =>
    let v := RoutineRun.attach [true] []
    some (v.1,t+v.2)
  | some (some (.found z),t) => some (z,t)
  | some (some (.next q),t) => do
    let (a,u) ← loop q
    return (a,t+u)
termination_by measure p
decreasing_by exact descends _ht

theorem loop_cost (p : Packet k) : Saves (loop p) (PathCursor.loop p) := by
  obtain ⟨d,hd⟩ := tick_cost p
  rw [loop,PathCursor.loop]
  split <;> rename_i ha <;> split <;> rename_i hb <;>
    rw [hd,ha] at hb <;> cases hb
  · exact same _
  · refine ⟨d,?_⟩
    simp only [Option.map_some];congr 2;omega
  · exact ⟨d,rfl⟩
  · rename_i q t
    obtain ⟨e,he⟩ := loop_cost q
    refine ⟨d+e,?_⟩
    rw [he]
    cases loop q with
    | none => rfl
    | some v =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
      congr 2
      omega
termination_by measure p
decreasing_by solve_by_elim [descends]

end FlatnessBits.FrameCursor

namespace FlatnessBits.FrameCursor
open LiftPath BranchTape SystemReader Polynomial
variable {k : ℕ}

def seed (rs : Queue k) : Option (Sum Bits Bits × ℕ) :=
  let a := WireWriter.collect WireWriter.item rs
  (scan k a.1 (by
    obtain ⟨t,ht,_⟩ := QueueOutput.certified rs
    refine ⟨rs,?_⟩
    unfold QueueOutput.emit at ht
    simp only [a,WireWriter.collect_eq,WireWriter.item_eq,ht])).map
    fun b ↦ (PackedLeaf.package a.1 b.1,a.2+b.2)

theorem seed_cost (rs : Queue k) : Saves (seed rs) (PathCursor.seed rs) := by
  unfold seed PathCursor.seed
  exact shift (cheaper _ _) (PackedLeaf.package _) _

def next (k : ℕ) (t : ℕ) (y : Sum Bits Bits) (h : WireStart.Good k y) : Option (Bits × ℕ) :=
  match y with
  | .inl bs => some (bs,t)
  | .inr bs => (loop ⟨bs,h⟩).map fun a ↦ (a.1,t+a.2)

theorem next_cost (t d : ℕ) (y : Sum Bits Bits) (h : WireStart.Good k y) :
    Saves (next k t y h) (PathCursor.next k (t+d) y h) := by
  cases y with
  | inl bs => exact ⟨d,rfl⟩
  | inr bs =>
    obtain ⟨e,he⟩ := loop_cost (k:=k) ⟨bs,h⟩
    refine ⟨d+e,?_⟩
    simp only [next,PathCursor.next,he,Option.map_map]
    cases loop (k:=k) ⟨bs,h⟩ <;> simp [Function.comp_def,add_left_comm,add_comm]

theorem seed_good (s : Input) (a : Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a)
    {y : Sum Bits Bits} {t : ℕ} (he : seed a.toList = some (y,t)) : WireStart.Good s.n y := by
  obtain ⟨u,hu,_⟩ := paid (seed_cost _) he
  rw [PathCursor.seed_eq] at hu
  exact WireStart.valid s a ha hu

def resume (s : Input) (a : Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a) : Option (Bits × ℕ) :=
  match he : seed a.toList with
  | none => none
  | some (y,t) => next s.n t y (seed_good s a ha he)

theorem resume_cost (s : Input) (a : Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a) :
    Saves (resume s a ha) (PathCursor.resume s a ha) := by
  obtain ⟨d,hd⟩ := seed_cost a.toList
  rw [resume,PathCursor.resume]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [hd,he] at hu <;> cases hu
  · exact same _
  · exact next_cost _ _ _ _

def start (s : Input) (xs : Bits) (h : xs = s.encode) : Option (Bits × ℕ) :=
  match he : DirectInitial.initial s.A s.b xs h with
  | none => none
  | some (a,t) => (resume s a (WireStart.legal s xs h he)).map fun v ↦ (v.1,t+v.2)

theorem start_cost (s : Input) (xs : Bits) (h : xs = s.encode) :
    Saves (start s xs h) (PathCursor.start s xs h) := by
  rw [start,PathCursor.start]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [he] at hu <;> cases hu
  · exact same _
  · exact shift (resume_cost _ _ _) id _

def solve (k : ℕ) (xs : Bits) (h : MarkerHeader.Encoded k xs) : Option (Bits × ℕ) :=
  let z := DirectHeader.systemInput k xs h
  (start z.1 xs (by
    obtain ⟨s,rfl,hs⟩ := h
    simp only [z,DirectHeader.decoded s k hs])).map (fun a ↦ (a.1,z.2+a.2))

theorem solve_cost (xs : Bits) (h : MarkerHeader.Encoded k xs) :
    Saves (solve k xs h) (PathCursor.run k xs h) := by
  unfold solve PathCursor.run
  exact shift (start_cost _ _ _) id _

theorem certified (k : ℕ) :
    ∃ f : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ a t, solve k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ = some (TapeReplay.encode a,t) ∧
      TapeEnd.valid A b a ∧
      t + (TapeReplay.encode a).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨f,hf⟩ := PathCursor.certified k
  refine ⟨f,?_⟩
  intro m A b
  obtain ⟨a,t,he,ha,_,hb⟩ := hf A b
  obtain ⟨u,hu,hut⟩ := transfer (solve_cost _ _) he
  exact ⟨a,u,hu,ha,(Nat.add_le_add_right hut _).trans hb⟩

end FlatnessBits.FrameCursor

namespace FlatnessBits.FrameCursor
open SystemReader
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem negative_iff :
    (∃ t, solve n (system A b) ⟨⟨m,n,A,b⟩,rfl,le_rfl⟩ = some ([true],t)) ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b) := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨a,t,ht,ha,_⟩ := hp A b
  cases a with
  | none => exact iff_of_true ⟨t,ht⟩ ha
  | some x =>
    have hf : contains_integral_point (rational_matrix_polyhedron A b) :=
      contains_integral_point_iff.mpr ⟨x,ha⟩
    simp [ht,TapeReplay.encode,hf]

theorem witness (hf : contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃! z : Fin n → ℤ, Int.cast ∘ z ∈ rational_matrix_polyhedron A b ∧
      ∃ t, solve n (system A b) ⟨⟨m,n,A,b⟩,rfl,le_rfl⟩ = some (false :: vector z,t) := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨a,t,ht,ha,_⟩ := hp A b
  cases a with
  | none => exact ((negative_iff A b).mp ⟨t,ht⟩ hf).elim
  | some x =>
    refine ⟨x,⟨ha,t,ht⟩,?_⟩
    rintro z ⟨_,u,hu⟩
    exact vector_injective (List.cons.inj (Prod.mk.inj (Option.some.inj
      (hu.symm.trans ht))).1).2

end FlatnessBits.FrameCursor
