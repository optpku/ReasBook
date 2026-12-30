/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MatrixCharge

/-! Read both column positions from the input. One program per dimension,
sharing all arithmetic code. The measured dispatch cost is exactly one
instruction per bit of the two unary indices. -/
namespace FlatnessBits.SelectMatrix
open MatrixPackets MatrixCommit Polynomial
variable {n : ℕ}

def index (i : ℕ) : Bits := List.replicate i true ++ [false]

def table : (d : ℕ) → (Fin d → Program) → Program
  | 0,_ => [.halt]
  | d+1,f => FieldBranch.choose (f 0) (table d fun i ↦ f i.succ)

theorem dispatch (f : Fin n → Program) (i : Fin n) {xs ys : Bits} {l t : ℕ}
    (h : run (f i) xs l = some (ys,t)) :
    run (table n f) (index i.val ++ xs) (l+(i.val+1)) = some (ys,t+(i.val+1)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      rw [table]
      exact FieldBranch.select_run _ _ false xs ys l t h
    | succ i =>
      have h₁ := ih (fun j ↦ f j.succ) i h
      rw [table]
      change run _ (true :: (index i.val ++ xs)) (l+(i.val+1)+1) = some (ys,t+(i.val+1)+1)
      exact FieldBranch.select_run _ _ true _ _ _ _ h₁

theorem table_size (f : Fin n → Program) {u : ℕ} (h : ∀ i, (f i).length ≤ u) :
    (table n f).length ≤ 1+n*(u+1) := by
  induction n with
  | zero => simp [table]
  | succ n ih =>
    have hi := ih (fun j ↦ f j.succ) (fun j ↦ h j.succ)
    have hz := h 0
    rw [table,FieldBranch.choose,List.length_append,List.length_cons,
      List.length_map,List.length_map,Nat.succ_mul]
    omega

def prefixBits (j k : Fin n) := index j.val ++ index k.val
def source (U : Conforti96.Change n) (a : ℤ) (j k : Fin n) := prefixBits j k ++ input U a
def select (d : ℕ) := table d fun j ↦ table d fun k ↦ (gather j k).code
def gatherCost (l : ℕ) := 1+l*(18*l+6)
def routed (d : ℕ) : BitRoutine where
  code := select d
  fuel := fun l ↦ gatherCost l + l
  polynomial := ⟨1+X*(18*X+6)+X,fun l ↦ by simp [gatherCost]⟩

theorem prefix_length (j k : Fin n) : (prefixBits j k).length = (k.val+1)+(j.val+1) := by
  simp [prefixBits,index]
  omega

variable (U : Conforti96.Change n) (a : ℤ) (j k : Fin n)

theorem selected_exact {t : ℕ}
    (h : run (gather j k).code (input U a) (gatherCost (input U a).length) =
      some (packet U a j k,t)) :
    run (select n) (source U a j k) (gatherCost (input U a).length+(prefixBits j k).length) =
      some (packet U a j k,t+(prefixBits j k).length) := by
  rw [prefix_length,source,prefixBits,List.append_assoc,← Nat.add_assoc,← Nat.add_assoc t]
  exact dispatch (fun s ↦ table n fun v ↦ (gather s v).code) j
    (dispatch (fun v ↦ (gather j v).code) k h)

theorem selected : (routed n).Emits (source U a j k) (packet U a j k) := by
  obtain ⟨t,ht⟩ := gathered U a j k
  have h := selected_exact U a j k ht
  refine ⟨_,run_mono h ?_⟩
  change _ ≤ gatherCost (source U a j k).length + (source U a j k).length
  rw [source,List.length_append]
  unfold gatherCost
  gcongr <;> omega

theorem select_size (d : ℕ) :
    (select d).length ≤ 1+d*((1+d*((d*d*(27*(d*d)+75)+1)+1))+1) := by
  exact table_size _ fun j ↦ table_size _ fun k ↦ code_size j k

def update (d : ℕ) := (routed d).seq write

theorem produces :
    (update n).Emits (source U a j k) (MatrixWrite.enc (U * Matrix.transvection k j (-a))) :=
  BitRoutine.chain (selected U a j k) (written U a j k)

theorem length_bound :
    (source U a j k).length ≤ 4*(RestoreSize.matrixSize U + EncodingSize.integer a) := by
  rw [source,List.length_append,prefix_length,MatrixPackets.size]
  have h₁ : n ≤ n*n := Nat.le_mul_of_pos_right n (Nat.zero_lt_of_lt j.isLt)
  have h₂ := square U
  omega

theorem measured : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (V : Conforti96.Change d)
    (b : ℤ) (s v : Fin d), ∃ t,
    IndexedCode.compute (update d) (source V b s v) =
      some (MatrixWrite.enc (V * Matrix.transvection v s (-b)),t) ∧
    (MatrixWrite.enc (V * Matrix.transvection v s (-b))).length < t ∧
    t ≤ p.eval (RestoreSize.matrixSize V + EncodingSize.integer b) := by
  obtain ⟨q,hq⟩ := (update 0).polynomial
  refine ⟨q.comp (4*X),?_⟩
  intro d V b s v
  obtain ⟨t,h,hl,ht⟩ := IndexedCode.measured (produces V b s v)
  refine ⟨t,h,hl,ht.trans ?_⟩
  change (update 0).fuel _ ≤ _
  rw [← hq,eval_comp,eval_mul,eval_ofNat,eval_X]
  exact evalMono _ (length_bound V b s v)

theorem size_bound (d : ℕ) : (update d).code.length ≤
    1+13*(1+d*((1+d*((d*d*(27*(d*d)+75)+1)+1))+1)) + (10+3*reader.code.length) := by
  change (ProgramChain.chain (select d) (FrameMachine.code true false reader.code)).length ≤ _
  rw [ProgramChain.chain,List.length_append,List.length_map,ProgramChain.size,FrameMachine.size,
    ProgramChain.base,FrameMachine.addr]
  have := select_size d
  omega

open ProgramChain in
def indexedPreamble (p : Program) : Program :=
  let v := p.toArray
  .push true false (base 0) :: List.ofFn fun i : Fin (13*p.length) ↦
    cell (base (i.val/13)) (base p.length) (v[i.val/13]?.getD .halt) (i.val%13)

theorem preamble_eq (p : Program) : indexedPreamble p = ProgramChain.preamble p := by
  simp only [indexedPreamble,ProgramChain.preamble,ProgramChain.body,List.getElem?_toArray]

def compiled (d : ℕ) :=
  let pre := indexedPreamble (select d)
  pre ++ (SignedColumn.indexedFrame reader.code).map (ProgramChain.shift pre.length)

theorem compiled_eq (d : ℕ) : compiled d = (update d).code := by
  simp only [compiled,preamble_eq,SignedColumn.same_code]
  rfl

def fuel (l : ℕ) :=
  let s := gatherCost l + l
  s*(2*s+4*reader.fuel s+2)+2 + ProgramChain.allowance l s+1

def evaluate (d : ℕ) (xs : Bits) := IndexedCode.evalCode (compiled d) xs (fuel xs.length)

theorem evaluate_eq (d : ℕ) (xs : Bits) :
    evaluate d xs = IndexedCode.compute (update d) xs := by
  rw [evaluate,compiled_eq]
  rfl

end FlatnessBits.SelectMatrix

namespace FlatnessBits.BinarySelect
open Polynomial MatrixPackets MatrixCommit
variable {n : ℕ} (U : Conforti96.Change n) (a : ℤ) (j k : Fin n)

def readIndex (l : ℕ) : BitRoutine :=
  ⟨UnaryRows.code,fun _ ↦ 15*l+5,⟨C (15*l+5),fun _ ↦ eval_C⟩⟩

theorem expand {i l : ℕ} (h : i ≤ l) :
    (readIndex l).Emits i.bits (SelectMatrix.index i) := by
  obtain ⟨t,he,ht⟩ := UnaryRows.linear i
  exact ⟨t,run_mono he (show t ≤ 15*l+5 by omega)⟩

def header (l : ℕ) :=
  let f := (readIndex l).head false
  f.tail.seq f

def source := natural j.val ++ (natural k.val ++ input U a)

def convert : BitRoutine where
  code := (header 0).code
  fuel := fun l ↦ (header l).fuel l
  polynomial := by
    let p : Polynomial ℕ := 2*X+4*(15*X+5)+4+2*X
    refine ⟨2*p+4*(15*X+5)+4+p*(8*(X+p)+5)+1,fun l ↦ ?_⟩
    simp only [eval_add,eval_mul,eval_X,eval_ofNat,eval_one,p]
    rfl

theorem source_size :
    (source U a j k).length ≤ 6*(RestoreSize.matrixSize U+EncodingSize.integer a)+2 ∧
    n ≤ (source U a j k).length := by
  have h₁ : n ≤ n*n := Nat.le_mul_of_pos_right n (Nat.zero_lt_of_lt j.isLt)
  have h₂ := square U
  have h₃ : j.val.size ≤ j.val := Nat.size_le.mpr (Nat.lt_two_pow_self)
  have h₄ : k.val.size ≤ k.val := Nat.size_le.mpr (Nat.lt_two_pow_self)
  simp only [source,List.length_append,natural_length,MatrixPackets.size]
  omega

theorem code_fixed (l : ℕ) : (header l).code = (header 0).code := by
  simp only [header,BitRoutine.seq,BitRoutine.tail,BitRoutine.head,readIndex]

theorem converted : convert.Emits (source U a j k) (SelectMatrix.source U a j k) := by
  let l := (source U a j k).length
  have hl : n ≤ l := (source_size U a j k).2
  have a₁ := BitRoutine.second j.val.bits (BitRoutine.first false (input U a)
    (expand (k.isLt.le.trans hl)))
  have a₂ := BitRoutine.first false (SelectMatrix.index k.val ++ input U a)
    (expand (j.isLt.le.trans hl))
  have hh : (header l).Emits (source U a j k) (SelectMatrix.source U a j k) := by
    rw [source,FramePair.natural_frame,FramePair.natural_frame,SelectMatrix.source,
      SelectMatrix.prefixBits,List.append_assoc]
    exact BitRoutine.chain a₁ a₂
  unfold BitRoutine.Emits at hh ⊢
  rw [code_fixed] at hh
  exact hh

def routine (d : ℕ) := convert.seq (SelectMatrix.update d)

theorem emits : (routine n).Emits (source U a j k)
    (MatrixWrite.enc (U * Matrix.transvection k j (-a))) :=
  BitRoutine.chain (converted U a j k) (SelectMatrix.produces U a j k)

theorem same_fuel (d : ℕ) : (routine d).fuel = (routine 0).fuel := by
  simp only [routine,SelectMatrix.update,BitRoutine.seq,SelectMatrix.routed]

theorem measured : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (V : Conforti96.Change d)
    (b : ℤ) (s v : Fin d), ∃ t,
    IndexedCode.compute (routine d) (source V b s v) =
      some (MatrixWrite.enc (V * Matrix.transvection v s (-b)),t) ∧
    (MatrixWrite.enc (V * Matrix.transvection v s (-b))).length < t ∧
    t ≤ p.eval (RestoreSize.matrixSize V + EncodingSize.integer b) := by
  obtain ⟨q,hq⟩ := (routine 0).polynomial
  refine ⟨q.comp (6*X+2),?_⟩
  intro d V b s v
  obtain ⟨t,h,hl,ht⟩ := IndexedCode.measured (emits V b s v)
  refine ⟨t,h,hl,ht.trans ?_⟩
  rw [same_fuel d]
  rw [← hq,eval_comp,eval_add,eval_mul,eval_ofNat,eval_X,eval_ofNat]
  exact evalMono _ (source_size V b s v).1

@[noinline] def relocate (offset : ℕ) (p : Program) :=
  p.map (ProgramChain.shift offset)

def compiled (d : ℕ) :=
  let pre := SelectMatrix.indexedPreamble convert.code
  pre ++ relocate pre.length (SelectMatrix.compiled d)

def fuel (l : ℕ) :=
  let s := convert.fuel l
  SelectMatrix.fuel s + ProgramChain.allowance l s + 1

theorem compiled_eq (d : ℕ) : compiled d = (routine d).code := by
  simp only [compiled,SelectMatrix.preamble_eq,SelectMatrix.compiled_eq]
  rfl

theorem fuel_eq (d l : ℕ) : fuel l = (routine d).fuel l := by
  simp only [fuel,routine,BitRoutine.seq,SelectMatrix.update,SelectMatrix.routed,SelectMatrix.fuel,
    MatrixCommit.write]

/-- Try a smaller amount of fuel before using the full polynomial.
This changes neither the output nor the number of transitions returned. -/
def trial (p : Program) (xs : Bits) (f : ℕ) :=
  match IndexedCode.evalCode p xs (min 2000000 f) with
  | none => IndexedCode.evalCode p xs f
  | some r => some r

theorem trial_eq (p : Program) (xs : Bits) (f : ℕ) :
    trial p xs f = IndexedCode.evalCode p xs f := by
  unfold trial
  rw [IndexedCode.exact_run,IndexedCode.exact_run]
  cases e : run p xs (min 2000000 f) with
  | none => rfl
  | some r =>
    rcases r with ⟨ys,t⟩
    exact (run_mono e (min_le_right _ f)).symm

def evaluate (d : ℕ) (xs : Bits) := trial (compiled d) xs (fuel xs.length)

theorem evaluate_eq (d : ℕ) (xs : Bits) :
    evaluate d xs = IndexedCode.compute (routine d) xs := by
  rw [evaluate,trial_eq,compiled_eq,fuel_eq d]
  rfl

end FlatnessBits.BinarySelect

namespace FlatnessBits.TimedSelect
open Conforti96 RestoreSize Polynomial MatrixCommit MatrixWrite
open BinarySelect (source evaluate fuel)
variable {n : ℕ} (U : Change n) (j k : Fin n) (a : ℤ)
attribute [local irreducible] evaluate fuel

def prepare :=
  WireWriter.join (WireWriter.naturalWord j.val)
    (WireWriter.join (WireWriter.naturalWord k.val) (MatrixCharge.source U a))

def initial := (prepare U j k a).2

theorem start :
    prepare U j k a = (source U a j k,initial U j k a) ∧
    initial U j k a ≤ MatrixCharge.initial U a + 9*(source U a j k).length+6 := by
  obtain ⟨x,hx,h₁⟩ := QueueSystem.nat_spec j.val
  obtain ⟨y,hy,h₂⟩ := QueueSystem.nat_spec k.val
  simp only [eval_mul,eval_ofNat,eval_X] at h₁ h₂
  simp only [initial,prepare,WireWriter.natural_eq,hx,hy,MatrixCharge.start,
    WireWriter.join_eq,QueueFields.cat_spec,source,List.length_append]
  exact ⟨trivial,by omega⟩

theorem ran : ∃ t, evaluate n (source U a j k) = some (enc (result U a j k),t) ∧
    t ≤ fuel (source U a j k).length := by
  obtain ⟨t,h,_,hb⟩ := IndexedCode.measured (BinarySelect.emits U a j k)
  exact ⟨t,by rw [BinarySelect.evaluate_eq]; exact h,by rw [BinarySelect.fuel_eq n]; exact hb⟩

def ticks := PacketRow.timeOf _ (ran U j k a)

theorem counted :
    evaluate n (source U a j k) = some (enc (result U a j k),ticks U j k a) ∧
    (enc (result U a j k)).length < ticks U j k a ∧
    ticks U j k a ≤ fuel (source U a j k).length := by
  obtain ⟨t,h,hl,hb⟩ := IndexedCode.measured (BinarySelect.emits U a j k)
  have ht := PacketRow.recorded _ (ran U j k a)
  refine ⟨ht.1,?_,ht.2⟩
  rw [← BinarySelect.evaluate_eq,ht.1] at h
  cases h
  exact hl

def run : Option (Change n × ℕ) := do
  let (xs,r) := prepare U j k a
  let (ys,t) ← evaluate n xs
  let (V,[],u) ← decode n ys | none
  return (V,r+t+u)

def cost := initial U j k a + ticks U j k a + readCost (result U a j k)

theorem execution :
    run U j k a = some (U * Matrix.transvection k j (-a),cost U j k a) := by
  simp only [run,(start U j k a).1,(counted U j k a).1,(read_cost _).1,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rfl

noncomputable def factor (s : ℕ) :=
  MatrixCharge.factor s + (9*(6*s+2)+6) + 3*fuel (6*s+2)

theorem factor_poly : ∃ p : Polynomial ℕ, ∀ s : ℕ, p.eval s = factor s := by
  obtain ⟨p,hp⟩ := (BinarySelect.routine 0).polynomial
  obtain ⟨q,hq⟩ := MatrixCharge.factor_poly
  refine ⟨q+(9*(6*X+2)+6)+3*p.comp (6*X+2),fun s ↦ ?_⟩
  simp only [factor,eval_add,eval_mul,eval_comp,eval_ofNat,eval_X,hp,hq,BinarySelect.fuel_eq 0]

theorem price {s : ℕ} (h : matrixSize U + EncodingSize.integer a ≤ s) :
    1 + cost U j k a ≤ factor s := by
  have hi := (start U j k a).2
  have he := MatrixCharge.price U j k a h
  unfold MatrixCharge.cost at he
  obtain ⟨_,hl,ht⟩ := counted U j k a
  have hr := (read_cost (result U a j k)).2
  have hs := (BinarySelect.source_size U a j k).1
  have hm : fuel (source U a j k).length ≤ fuel (6*s+2) := by
    obtain ⟨p,hp⟩ := (BinarySelect.routine n).polynomial
    rw [BinarySelect.fuel_eq n,BinarySelect.fuel_eq n,← hp,← hp]
    exact evalMono _ (by omega)
  unfold cost factor
  omega

noncomputable def cap (s : ℕ) := s*factor s

theorem cap_poly : ∃ p : Polynomial ℕ, ∀ s : ℕ, p.eval s = cap s := by
  obtain ⟨p,hp⟩ := factor_poly
  exact ⟨X*p,fun s ↦ by rw [eval_mul,eval_X,hp,cap]⟩

theorem factor_mono {x y : ℕ} (h : x ≤ y) : factor x ≤ factor y := by
  obtain ⟨p,hp⟩ := factor_poly
  rw [← hp,← hp]
  exact evalMono _ h

theorem cap_add (s t : ℕ) : cap s + cap t ≤ cap (s+t) := by
  simp only [cap,Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left s (factor_mono (Nat.le_add_right _ _)))
    (Nat.mul_le_mul_left t (factor_mono (Nat.le_add_left _ _)))

theorem cap_id (s : ℕ) : s ≤ cap s :=
  Nat.le_mul_of_pos_right s (by unfold factor; omega)

theorem combined (B : RationalBasis n) {s : ℕ} (h : WordBasisColumns.cost B U ≤ s) :
    s + cost U j k a ≤ cap (s + WordShear.cost U j k a) := by
  let t := s + WordShear.cost U j k a
  have hp : 1 + cost U j k a ≤ factor t :=
    price U j k a (Nat.add_le_add ((MatrixCharge.matrix_le U B j).trans h) (MatrixCharge.scalar_le U j k a))
  have hn : 1 ≤ t := by
    have := MatrixCharge.scalar_le U j k a
    rw [EncodingSize.integer_eq] at this
    unfold t
    omega
  have ht := Nat.mul_le_mul_left t hp
  rw [Nat.mul_add,Nat.mul_one] at ht
  have hx := Nat.mul_le_mul_right (cost U j k a) hn
  rw [Nat.one_mul] at hx
  change _ ≤ t * factor t
  have : s ≤ t := Nat.le_add_right _ _
  omega

end FlatnessBits.TimedSelect
