/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PackedAccounting

namespace FlatnessBits.PackedLeaf
open LiftPath BranchTape ResidualStorage Retained SystemReader
variable {k : ℕ}

def zero (xs : Bits) : Option (Bool × ℕ) := do
  let (_,ys,t) ← Cursor.payload xs
  let (cols,_,u) ← Cursor.payload ys
  let (b,_,v) := LiveGuard.probe cols
  return (b,t+u+v)

def overhead (s : Input) := 3*s.m.size+2+(3*s.n.size+2)+(if s.n = 0 then 3 else 4)

theorem detects (s : Input) (tail : Bits) :
    zero (s.encode ++ tail) = some (decide (s.n = 0),overhead s) := by
  have e : s.n.bits = [] ↔ s.n = 0 := by
    rw [← List.length_eq_zero_iff,Nat.size_eq_bits_len,Nat.size_eq_zero]
  simp only [zero,Input.encode,system,List.append_assoc,MarkerHeader.field,Option.bind_eq_bind,
    Option.bind_some,LiveGuard.probe_eq,overhead,
    Option.pure_def,e]
  by_cases hz : s.n = 0
  · simp [hz]
  · simp [hz,mt e.mp hz]

def charge (r : Residual k) := 4+PackedAccounting.cost r+overhead r.s

theorem bound (r : Residual k) : charge r ≤ 24*(record r).length := by
  have h := PackedAccounting.cost_bound r
  have hl : 2*r.s.m.size + 1 + (2*r.s.n.size+1) ≤ (record r).length := by
    simp only [record,Input.encode,system,List.length_append,natural_length]
    omega
  unfold charge overhead
  split <;> omega

def Valid (k : ℕ) (xs : Bits) := ∃ rs : Queue k, xs = encode rs

theorem starts {xs ys : Bits} {u : ℕ} (h : Valid k xs)
    (e : LiveGuard.probe xs = (false,ys,u)) : MarkerPrefix.Starts k ys := by
  obtain ⟨rs,rfl⟩ := h
  rw [LiveGuard.probe_eq] at e
  have he := (Prod.mk.inj (Prod.mk.inj e).2).1
  rw [← he]
  cases rs with
  | nil => cases e
  | cons r rs => exact MarkerPrefix.starts r (encode rs)

abbrev Row (k : ℕ) := Residual k × Bits × Bits × Bool

def fetch (k : ℕ) (xs : Bits) (h : Valid k xs) : Option (Option (Row k) × ℕ) :=
  match e : LiveGuard.probe xs with
  | (true,_,t) => some (none,t)
  | (false,ys,t) => do
    let (b,u) ← zero ys
    let (r,raw,tail,v) ← Retained.read k ys (starts h e)
    return (some (r,raw,tail,b),t+v+u)

theorem nil (h : Valid k []) : fetch k [] h = some (none,3) := rfl

theorem fetched (r : Residual k) (rs : Queue k) (h : Valid k (encode (r::rs))) :
    fetch k (encode (r::rs)) h =
      some (some (r,left r (encode rs),encode rs,decide (r.s.n = 0)),charge r) := by
  have hn : encode (r::rs) ≠ [] := nonempty r (encode rs)
  have e : LiveGuard.probe (encode (r::rs)) = (false,encode (r::rs),4) := by
    rw [LiveGuard.probe_eq,if_neg hn];simp [hn]
  have z : zero (encode (r::rs)) = some (decide (r.s.n = 0),overhead r.s) := by
    change zero (record r ++ encode rs) = _
    rw [record,List.append_assoc,List.append_assoc]
    exact detects _ _
  have a : ∀ hh : MarkerPrefix.Starts k (encode (r::rs)),
      Retained.read k _ hh = some (r,left r (encode rs),encode rs,PackedAccounting.cost r) :=
    fun hh ↦ PackedAccounting.record_exact r (encode rs) hh
  rw [fetch]
  split <;> rename_i he <;> rw [e] at he <;> cases he
  simp only [z,a,Option.bind_eq_bind,Option.bind_some,Option.pure_def,charge]

end FlatnessBits.PackedLeaf

namespace FlatnessBits.PackedLeaf
open LiftPath BranchTape ResidualStorage Retained
variable {k : ℕ}

theorem parsed {xs raw tail : Bits} {r : Residual k} {b : Bool} {u : ℕ} {h : Valid k xs}
    (e : fetch k xs h = some (some (r,raw,tail,b),u)) :
    Valid k tail ∧ tail.length < xs.length ∧ raw = left r tail ∧ (b = true ↔ r.s.n = 0) := by
  obtain ⟨rs,rfl⟩ := h
  cases rs with
  | nil => cases e
  | cons v vs =>
    rw [fetched] at e
    cases e
    refine ⟨⟨vs,rfl⟩,?_,rfl,by simp⟩
    have hp : 0 < (record r).length := List.length_pos_iff.mpr (by
      simpa using nonempty r [])
    change _ < (record r ++ encode vs).length
    rw [List.length_append]
    omega

theorem empty_vector (r : Residual k) (hz : r.s.n = 0) :
    ([] : Bits) = vector (0 : Fin r.s.n → ℤ) := by
  generalize r.s.n = n at hz ⊢
  subst n
  rfl

def scan (k : ℕ) (xs : Bits) (h : Valid k xs) : Option (Option Bits × ℕ) :=
  match e : fetch k xs h with
  | none => none
  | some (none,t) => some (none,t)
  | some (some (r,raw,tail,true),u) =>
    let hh := parsed e
    let w := PackedPoint.solve r (retain hh.2.2.1) [] ⟨0,empty_vector r (hh.2.2.2.mp rfl)⟩
    some (some w.1,u+w.2)
  | some (some (_,_,tail,false),u) => do
    let (z,t) ← scan k tail (parsed e).1
    return (z,u+t)
termination_by xs.length
decreasing_by exact (parsed e).2.1

theorem end_scan (h : Valid k []) : scan k [] h = some (none,3) := by
  rw [scan];rfl

theorem skip (r : Residual k) (rs : Queue k) (h : Valid k (encode (r::rs))) (hn : r.s.n ≠ 0) :
    scan k (encode (r::rs)) h =
      (scan k (encode rs) ⟨rs,rfl⟩).map fun y ↦ (y.1,charge r+y.2) := by
  have g := fetched r rs h
  rw [decide_eq_false hn] at g
  rw [scan]
  split <;> rename_i he <;> rw [g] at he <;> cases he
  cases scan k (encode rs) ⟨rs,rfl⟩ <;> rfl

theorem stop (r : Residual k) (rs : Queue k) (h : Valid k (encode (r::rs))) (hz : r.s.n = 0) :
    scan k (encode (r::rs)) h =
      let w := PackedPoint.solve r (saved r (encode rs)) [] ⟨0,empty_vector r hz⟩
      some (some w.1,charge r+w.2) := by
  have g := fetched r rs h
  rw [decide_eq_true hz] at g
  rw [scan]
  split <;> rename_i he <;> rw [g] at he <;> cases he
  rfl

end FlatnessBits.PackedLeaf

namespace FlatnessBits.PackedLeaf
open LiftPath BranchTape ResidualStorage Retained Polynomial
variable {k : ℕ}

def tag (z : Fin k → ℤ) := TapeReplay.encode (some z)

def short (a : Option (Fin k → ℤ)) (t : ℕ) := ∀ z, a = some z → (tag z).length < t

theorem recovered (r : Residual k) (rs : Queue k) (h : Valid k (encode (r::rs)))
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

theorem scan_cost (rs : Queue k) (h : Valid k (encode rs)) :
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

def result (rs : Queue k) : Option (Fin k → ℤ) → Sum Bits Bits
  | none => .inr (encode rs)
  | some z => .inl (tag z)

def package (xs : Bits) : Option Bits → Sum Bits Bits
  | none => .inr xs
  | some bs => .inl bs

def batch (rs : Queue k) : Option (Sum Bits Bits × ℕ) :=
  let a := WireWriter.collect WireWriter.item rs
  (scan k a.1 (by
    obtain ⟨t,ht,_⟩ := QueueOutput.certified rs
    refine ⟨rs,?_⟩
    unfold QueueOutput.emit at ht
    simp only [a,WireWriter.collect_eq,WireWriter.item_eq,ht])).map
    fun b ↦ (package a.1 b.1,a.2+b.2)

noncomputable def budget (k : ℕ) : Polynomial ℕ :=
  QueueOutput.budget k + (C (24*factor k)*X+3) + PackedPoint.limit k

theorem certified (rs : Queue k) :
    ∃ z u t, FrontierFinish.run rs = some (z,u) ∧ batch rs = some (result rs z,t) ∧
      short z t ∧ t ≤ (budget k).eval (storage rs) := by
  obtain ⟨z,u,t,hu,ht,hs,hb⟩ := scan_cost rs ⟨rs,rfl⟩
  obtain ⟨v,hv,_⟩ := QueueOutput.certified rs
  have hw := QueueOutput.charge rs []
  rw [List.append_nil,QueueOutput.debit,hv] at hw
  refine ⟨z,u,v+t,hu,?_,fun x e ↦ (hs x e).trans_le (Nat.le_add_left _ _),?_⟩
  · have go : ∀ a : Bits × ℕ, a = (encode rs,v) → ∀ ha : Valid k a.1,
        ((scan k a.1 ha).map fun b ↦ (package a.1 b.1,a.2+b.2)) = some (result rs z,v+t) := by
      intro a he;subst a;intro ha
      rw [ht];cases z <;> rfl
    apply go
    rw [WireWriter.collect_eq,WireWriter.item_eq]
    exact hv
  · have he := ResidualStorage.length rs
    rw [budget,eval_add,eval_add,eval_add,eval_mul,eval_C,eval_X,eval_ofNat,Nat.mul_assoc]
    omega

end FlatnessBits.PackedLeaf

namespace FlatnessBits.PackedLeaf
open LiftPath BranchTape ResidualStorage Retained
variable {k : ℕ}

/-- Charges for the exact sequence of records that the scanner crosses. -/
def crossed (rs : Queue k) := (rs.map charge).sum

theorem crossed_bound (rs : Queue k) : crossed rs ≤ 24*(encode rs).length := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    change charge r + crossed rs ≤ 24*(record r ++ encode rs).length
    rw [List.length_append,Nat.mul_add]
    exact Nat.add_le_add (bound r) ih

def readBatch (rs : Queue k) := scan k (encode rs) ⟨rs,rfl⟩

theorem pass (ps rs : Queue k) (hp : ∀ r ∈ ps,0 < r.s.n) :
    readBatch (ps++rs) =
      (readBatch rs).map fun a ↦ (a.1,crossed ps+a.2) := by
  induction ps with
  | nil =>
    rw [List.nil_append]
    cases readBatch rs <;> simp [crossed]
  | cons r ps ih =>
    have e : readBatch ((r::ps)++rs) =
        (readBatch (ps++rs)).map fun a ↦ (a.1,charge r+a.2) :=
      skip r (ps++rs) _ (hp r List.mem_cons_self).ne'
    rw [e,ih (fun x hx ↦ hp x (List.mem_cons_of_mem _ hx))]
    rcases readBatch rs with _ | ⟨a,t⟩ <;> simp [crossed,Nat.add_assoc]

theorem exhausted (rs : Queue k) (hp : ∀ r ∈ rs,0 < r.s.n) :
    readBatch rs = some (none,crossed rs+3) := by
  have h := pass rs [] hp
  rw [List.append_nil,show readBatch ([] : Queue k) = some (none,3) from end_scan _] at h
  exact h

theorem early (ps : Queue k) (r : Residual k) (hp : ∀ v ∈ ps,0 < v.s.n)
    (hz : r.s.n = 0) :
    ∃ t, (tag (r.path.apply 0)).length < t ∧ t ≤ (PackedPoint.limit k).eval r.costSize ∧
      ∀ rs : Queue k, readBatch (ps++r::rs) =
        some (some (tag (r.path.apply 0)),crossed ps+(charge r+t)) := by
  obtain ⟨t,ht,hl,hb⟩ := recovered r [] ⟨_,rfl⟩ hz
  refine ⟨t,hl,hb,?_⟩
  intro rs
  have e : readBatch (r::rs) = readBatch [r] := by
    unfold readBatch
    rw [stop r rs _ hz,stop r [] _ hz,PackedPoint.independence r (saved r (encode rs))
      (saved r (encode []))]
  rw [pass ps _ hp,e]
  change (readBatch [r]).map _ = _
  unfold readBatch
  rw [ht];rfl

end FlatnessBits.PackedLeaf

namespace FlatnessBits.PackedLeaf
open LiftPath BranchTape ResidualStorage SystemReader
open Conforti96.RationalOrthogonal
variable {k : ℕ}

theorem field_paid (q : ℚ) : (rational q).length ≤ FieldReader.cost q.num q.den := by
  rw [FieldReader.exact_cost,rational,List.length_append,integer,List.length_cons,
    natural_length,natural_length]
  omega

theorem row_paid {n : ℕ} (v : Fin n → ℚ) : (rationals v).length ≤ FieldReader.rowCost v := by
  rw [rationals,flat_length,FieldReader.rowCost]
  exact Finset.sum_le_sum fun i _ ↦ field_paid (v i)

theorem system_paid (s : Input) : s.encode.length < MarkerHeader.cost s := by
  have g : ((List.ofFn fun i ↦ s.A i).flatMap rationals).length ≤
      FieldSystem.grid (fun i ↦ s.A i) := by
    rw [flat_length,FieldSystem.grid]
    exact Finset.sum_le_sum fun i _ ↦ row_paid (s.A i)
  have b := row_paid s.b
  simp only [MarkerHeader.cost,FieldSystem.ticks,MarkerHeader.overhead,Input.encode,
    system,List.length_append,natural_length]
  omega

theorem record_paid (r : Residual k) : (record r).length < PackedAccounting.cost r := by
  have hs := system_paid r.s
  rw [record,List.length_append,List.length_append,ResidualPath.length,
    ResidualFrame.length,PackedAccounting.cost]
  omega

theorem covered (rs : Queue k) : (encode rs).length ≤ crossed rs := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    change (record r ++ encode rs).length ≤ charge r + crossed rs
    rw [List.length_append]
    apply Nat.add_le_add _ ih
    have := record_paid r
    unfold charge
    omega

theorem negative {rs : Queue k} {t : ℕ} (h : readBatch rs = some (none,t)) :
    (∀ r ∈ rs,0 < r.s.n) ∧ t = crossed rs+3 ∧ (encode rs).length < t := by
  have hp : ∀ r ∈ rs,0 < r.s.n := by
    induction rs generalizing t with
    | nil => simp
    | cons r rs ih =>
      by_cases hz : r.s.n = 0
      · obtain ⟨v,hv,_,_⟩ := recovered r rs ⟨_,rfl⟩ hz
        unfold readBatch at h
        rw [hv] at h;cases h
      · unfold readBatch at h
        rw [skip r rs _ hz] at h
        obtain ⟨⟨a,u⟩,hu,he⟩ := Option.map_eq_some_iff.mp h
        cases he
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact Nat.pos_of_ne_zero hz
        · exact ih hu x hx
  rw [exhausted rs hp] at h
  cases h
  exact ⟨hp,rfl,by have := covered rs;omega⟩

def volume (y : Sum Bits Bits) := y.elim List.length List.length

theorem scan_paid (rs : Queue k) (a : Option Bits) (t : ℕ)
    (h : readBatch rs = some (a,t)) : volume (package (encode rs) a) < t := by
  cases a with
  | none => exact (negative h).2.2
  | some bs =>
    obtain ⟨z,u,v,_,hv,hs,_⟩ := scan_cost rs ⟨rs,rfl⟩
    unfold readBatch at h
    rw [hv] at h
    cases z with
    | none => cases h
    | some z => cases h;exact hs z rfl

theorem batch_paid (rs : Queue k) {y : Sum Bits Bits} {t : ℕ}
    (h : batch rs = some (y,t)) : volume y < t := by
  obtain ⟨v,hv,_⟩ := QueueOutput.certified rs
  have he : WireWriter.collect WireWriter.item rs = (encode rs,v) := by
    rw [WireWriter.collect_eq,WireWriter.item_eq]
    exact hv
  have go : ∀ b : Bits × ℕ, b = (encode rs,v) → ∀ hb : Valid k b.1,
      ((scan k b.1 hb).map fun a ↦ (package b.1 a.1,b.2+a.2)) = some (y,t) →
        volume y < t := by
    intro b e;subst b;intro hb hm
    obtain ⟨⟨a,u⟩,hu,ha⟩ := Option.map_eq_some_iff.mp hm
    cases ha
    exact (scan_paid rs a u hu).trans_le (Nat.le_add_left _ _)
  exact go _ he _ h

end FlatnessBits.PackedLeaf
