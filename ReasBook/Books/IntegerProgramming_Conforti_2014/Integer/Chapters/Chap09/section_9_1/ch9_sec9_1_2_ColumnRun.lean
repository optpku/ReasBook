/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnTape

/-! Keep the remaining input behind a framed accumulator.
All copying and replacement below is performed by finite programs. -/
namespace FlatnessBits.ColumnRun
open FractionTape ColumnTape FractionExpr Binary Conforti96 MatrixPackets Polynomial
open BasisProducts (raw row terms)
open WordBasisColumns (size entry)

def removeFrame := BitRoutine.head false MatrixCommit.copyBits

theorem removed (xs ys : Bits) : removeFrame.Emits (frame xs ++ ys) (xs ++ ys) :=
  BitRoutine.first false ys (MatrixCommit.copy_spec xs)

def finish := FieldOps.discard.tail.seq removeFrame

theorem finished (xs ys : Bits) : finish.Emits (frame xs ++ ys) xs := by
  have hd : FieldOps.discard.Emits ys [] := ⟨1,rfl⟩
  have h := BitRoutine.chain (BitRoutine.second xs hd) (removed xs [])
  rwa [List.append_nil xs] at h

def cycleCode (a b : BitRoutine) :=
  BitRoutine.duplicate.seq (FieldOps.drop.tail.seq ((BitRoutine.head true removeFrame).seq
    ((BitRoutine.head true a).seq (BitRoutine.head true b))))

theorem cycle_spec {a b : BitRoutine} {xs ys zs ws : Bits}
    (ha : a.Emits (xs ++ ys) zs) (hb : b.Emits zs ws) :
    (cycleCode a b).Emits (frame xs ++ ys) (frame ws ++ ys) := by
  have h₁ := BitRoutine.dup (frame xs ++ ys)
  have h₂ := BitRoutine.second (frame xs ++ ys) (FieldOps.dropped xs ys)
  have h₃ := BitRoutine.first true ys (removed xs ys)
  have h₄ := BitRoutine.first true ys ha
  have h₅ := BitRoutine.first true ys hb
  exact BitRoutine.chain h₁ (BitRoutine.chain h₂ (BitRoutine.chain h₃ (BitRoutine.chain h₄ h₅)))

def advanceColumn (n k : ℕ) :=
  cycleCode ((loader (front n k)).seq RawAdd.products) ((loader (back n)).seq RawAdd.finish)

theorem fuel_seq {a b c d : BitRoutine} (ha : a.fuel = c.fuel) (hb : b.fuel = d.fuel) :
    (a.seq b).fuel = (c.seq d).fuel := by simp only [BitRoutine.seq,ha,hb]

theorem fuel_head {a b : BitRoutine} (ha : a.fuel = b.fuel) :
    (BitRoutine.head true a).fuel = (BitRoutine.head true b).fuel := by
  simp only [BitRoutine.head,ha]

theorem same_fuel (n k : ℕ) :
    (advanceColumn n k).fuel = (advanceColumn 0 0).fuel := by
  unfold advanceColumn cycleCode
  apply fuel_seq rfl
  apply fuel_seq rfl
  apply fuel_seq rfl
  exact fuel_seq (fuel_head (fuel_seq rfl rfl)) (fuel_head (fuel_seq rfl rfl))

variable {n : ℕ} (B : RationalBasis n) (U : Change n)

def suffix (i : ℕ) (c : Cell n) := FractionFold.sum ((row B U c).drop i)
def acc (i : ℕ) := pack (suffix B U i)
def state (i : ℕ) := frame (acc B U i) ++ BasisProducts.output B U
def result := pack fun c : Cell n ↦ entry B U c.1 c.2
def seed (d : ℕ) := frame (pack fun _ : Cell d ↦ Expr.lit 0)

theorem at_end : state B U n = seed n ++ BasisProducts.output B U := by
  have h : suffix B U n = fun _ ↦ Expr.lit 0 := by
    funext c
    rw [suffix,List.drop_eq_nil_of_le (by simp [row])]
    rfl
  rw [state,acc,h]
  rfl

theorem at_start : acc B U 0 = result B U := by
  unfold acc result
  congr 1

theorem previous (k : Fin n) :
    suffix B U k.val = update (terms B U) (suffix B U (k.val+1)) k := by
  funext c
  have h : k.val < (row B U c).length := by simp [row]
  have he : (row B U c)[k.val] = terms B U (c,k) := by simp [row]
  rw [suffix,List.drop_eq_getElem_cons h,he]
  rfl

theorem cycle (k : Fin n) :
    (advanceColumn n k.val).Emits (state B U (k.val+1)) (state B U k.val) := by
  simp only [state,acc]
  rw [previous B U k]
  exact cycle_spec (ColumnTape.first (terms B U) (suffix B U (k.val+1)) k)
    (ColumnTape.second (terms B U) (suffix B U (k.val+1)) k)

theorem weight_drop (l : List Expr) (i : ℕ) :
    weight (FractionFold.sum (l.drop i)) ≤ weight (FractionFold.sum l) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.drop_succ_cons]
      apply (ih i).trans
      simp [FractionFold.sum,weight]
      omega

theorem suffix_bound (i : ℕ) (c : Cell n) :
    (raw (suffix B U i c)).length ≤ 4*(4+10*size B U) := by
  have h : FractionFold.sum (row B U c) = entry B U c.1 c.2 := BasisProducts.expression B U c
  refine (RawAdd.length _).trans (Nat.mul_le_mul_left _ ((weight_drop (row B U c) i).trans ?_))
  rw [h]
  exact WordBasisColumns.entry_weight B U _ _

theorem acc_bound (i : ℕ) : (acc B U i).length ≤ size B U * (4*(4+10*size B U)) := by
  have h (l : List (Cell n)) :
      (l.flatMap (raw ∘ suffix B U i)).length ≤ l.length * (4*(4+10*size B U)) := by
    induction l with
    | nil => simp
    | cons c l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (suffix_bound B U i c)
  refine (h (cells n)).trans (Nat.mul_le_mul_right _ ?_)
  rw [MatrixPackets.count]
  exact (MatrixPackets.square U).trans (Nat.le_add_left _ _)

theorem frame_bound (i : ℕ) :
    (frame (acc B U i)).length ≤ 2*(size B U * (4*(4+10*size B U))) + 1 := by
  rw [SignedSum.frame_size]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (acc_bound B U i)) _

end FlatnessBits.ColumnRun

namespace FlatnessBits.ColumnRun
open Conforti96 Polynomial WordBasisColumns

def Within (code : Program) (xs ys : Bits) (L : ℕ) : Prop :=
  ∃ t, run code xs L = some (ys,t)

theorem enlarge {p : Program} {xs ys : Bits} {s t : ℕ}
    (h : Within p xs ys s) (le : s ≤ t) : Within p xs ys t := by
  obtain ⟨v,hv⟩ := h
  exact ⟨_,run_mono hv le⟩

def overhead (L a : ℕ) := ProgramChain.allowance L a + 1

theorem compose {p q : Program} {x y z : Bits} {a b L : ℕ}
    (h : Within p x y a) (k : Within q y z b) (hl : x.length ≤ L) :
    Within (ProgramChain.chain p q) x z (b+overhead L a) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  obtain ⟨t,he,ht⟩ := ProgramChain.execute_chain hu hv
  have ha : u ≤ a := (cost_bounds hu).2.1
  have hb : t ≤ ProgramChain.allowance L a := ht.trans
    (Nat.mul_le_mul ha (by omega))
  exact ⟨_,run_mono he (by unfold overhead; omega)⟩

def chain (d : ℕ) : ℕ → Program
  | 0 => finish.code
  | i+1 => ProgramChain.chain (advanceColumn d i).code (chain d i)

def program (d : ℕ) : Program :=
  ProgramChain.chain (BasisProducts.routine d).code
    (ProgramChain.chain (AttachWord.routine (seed d)).code (chain d d))

variable {n : ℕ} (B : RationalBasis n) (U : Change n)

theorem series {L a b : ℕ} (space : ∀ i, (state B U i).length ≤ L)
    (step : ∀ k : Fin n, Within (advanceColumn n k.val).code
      (state B U (k.val+1)) (state B U k.val) a)
    (close : Within finish.code (state B U 0) (result B U) b) (i : ℕ) (hi : i ≤ n) :
    Within (chain n i) (state B U i) (result B U) (b+i*overhead L a) := by
  induction i with
  | zero => simpa only [chain,zero_mul,add_zero] using close
  | succ i ih =>
    rw [chain,Nat.succ_mul,← Nat.add_assoc]
    exact compose (step ⟨i,hi⟩) (ih (Nat.le_of_succ_le hi)) (space _)

theorem stage_bound (L : ℕ) (space : ∀ i, (state B U i).length ≤ L) :
    Within (chain n n) (state B U n) (result B U)
      (finish.fuel L + n*overhead L ((advanceColumn 0 0).fuel L)) := by
  apply series B U space _ _ n le_rfl
  · intro k
    obtain ⟨p,hp⟩ := (advanceColumn 0 0).polynomial
    apply enlarge (s := (advanceColumn n k.val).fuel (state B U (k.val+1)).length)
      (cycle B U k)
    rw [same_fuel,← hp,← hp]
    exact evalMono p (space _)
  · obtain ⟨q,hq⟩ := finish.polynomial
    have he : Within finish.code (state B U 0) (result B U) (finish.fuel (state B U 0).length) := by
      rw [← at_start B U]
      exact finished _ _
    apply enlarge he
    rw [← hq,← hq]
    exact evalMono q (space _)

end FlatnessBits.ColumnRun

namespace FlatnessBits.ColumnRun
open Conforti96 Polynomial WordBasisColumns
open Binary (frame)

/-- Input bit length suffices. No values from a decoded matrix are needed
to evaluate this fuel or to generate the program for a given dimension. -/
def storage (s : ℕ) :=
  2*(s*(4*(4+10*s))) + 1 + (BasisProducts.routine 0).fuel s

def limit (s : ℕ) :=
  let l := storage s
  finish.fuel l + s*overhead l ((advanceColumn 0 0).fuel l) +
    overhead l (2*l+2) + overhead s ((BasisProducts.routine 0).fuel s)

noncomputable def charge (u v : Polynomial ℕ) :=
  v * (8*(u+v)+5) + 1

theorem price (u v : Polynomial ℕ) (s : ℕ) :
    (charge u v).eval s = overhead (u.eval s) (v.eval s) := by
  simp only [charge,overhead,ProgramChain.allowance,eval_add,eval_mul,eval_one,eval_ofNat]

theorem polynomial : ∃ p : Polynomial ℕ, ∀ s, p.eval s = limit s := by
  obtain ⟨f,hf⟩ := (BasisProducts.routine 0).polynomial
  obtain ⟨g,hg⟩ := (advanceColumn 0 0).polynomial
  obtain ⟨h,hh⟩ := finish.polynomial
  let l := 2*(X*(4*(4+10*X))) + 1 + f
  have hl (s : ℕ) : l.eval s = storage s := by
    simp only [l,storage,eval_add,eval_one,eval_mul,eval_ofNat,eval_X,hf]
  refine ⟨h.comp l + X*charge l (g.comp l) + charge l (2*l+2) + charge X f,?_⟩
  intro s
  simp only [eval_add,eval_mul,price,eval_comp,hl,hg,hh,hf,eval_X,eval_ofNat,limit]

variable {n : ℕ} (B : RationalBasis n) (U : Change n)

theorem small (s : ℕ) (hs : size B U ≤ s)
    (hw : (BasisProducts.output B U).length ≤ (BasisProducts.routine 0).fuel s) (i : ℕ) :
    (state B U i).length ≤ storage s := by
  rw [state,List.length_append]
  apply Nat.add_le_add _ hw
  apply (frame_bound B U i).trans
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hs
    (Nat.mul_le_mul_left 4 (Nat.add_le_add_left (Nat.mul_le_mul_left 10 hs) 4)))) 1

theorem pad {i j : ℕ} (h : i ≤ j) (a b c d : ℕ) :
    a+i*b+c+d ≤ a+j*b+c+d :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_right b h) a) c) d

set_option maxRecDepth 4096 in
theorem executed :
    Within (program n) (BasisFields.source B U) (result B U)
      (limit (BasisFields.source B U).length) := by
  let s := (BasisFields.source B U).length
  have hs : size B U ≤ s := by
    unfold s size
    rw [BasisFields.size]
    omega
  have hn : n ≤ s := ((PrintedLength.dimension B).trans (Nat.le_add_right _ _)).trans hs
  have h := BasisProducts.emits B U
  obtain ⟨t,ht,hl,hu⟩ := BitRoutine.measured h
  rw [BasisProducts.same_fuel n] at ht hu
  have hp : Within (BasisProducts.routine n).code (BasisFields.source B U)
      (BasisProducts.output B U) ((BasisProducts.routine 0).fuel s) := ⟨_,ht⟩
  have hw : (BasisProducts.output B U).length ≤ (BasisProducts.routine 0).fuel s := hl.le.trans hu
  have hx := small B U s hs hw
  have he := hx n
  rw [at_end,List.length_append] at he
  have ha : Within (AttachWord.routine (seed n)).code (BasisProducts.output B U)
      (state B U n) (2*storage s+2) := by
    rw [at_end]
    exact ⟨_,run_mono (AttachWord.exact_run _ _) (by simp only [AttachWord.routine]; omega)⟩
  have hq := stage_bound B U (storage s) hx
  have hr := compose ha hq (show (BasisProducts.output B U).length ≤ storage s by omega)
  apply enlarge (compose hp hr (le_refl s))
  unfold limit
  exact pad hn (finish.fuel (storage s))
    (overhead (storage s) ((advanceColumn 0 0).fuel (storage s)))
    (overhead (storage s) (2*storage s+2)) (overhead s ((BasisProducts.routine 0).fuel s))

def eval (d : ℕ) (xs : Bits) := IndexedCode.evalCode (program d) xs (limit xs.length)

theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (V : Change d),
    ∃ t, eval d (BasisFields.source A V) = some (result A V,t) ∧
    (result A V).length < t ∧ t ≤ p.eval (A.encodingSize + RestoreSize.matrixSize V) := by
  obtain ⟨p,hp⟩ := polynomial
  refine ⟨p.comp (3*X),?_⟩
  intro d A V
  obtain ⟨t,ht⟩ := executed A V
  obtain ⟨_,hu,hv⟩ := cost_bounds ht
  refine ⟨t,?_,by simpa using hv,hu.trans ?_⟩
  · rw [eval,IndexedCode.exact_run]
    exact ht
  · rw [← hp,eval_comp,eval_mul,eval_ofNat,eval_X]
    apply evalMono
    rw [BasisFields.size]
    have := MatrixPackets.square V
    omega

theorem identifies (c : FractionTape.Cell n) :
    FractionExpr.val (entry B U c.1 c.2) = RationalOrthogonal.columns B U c.1 c.2 :=
  WordBasisColumns.value B U _ _

end FlatnessBits.ColumnRun
