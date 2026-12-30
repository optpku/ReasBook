/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TableWire
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FlagExchange

/-! Read the three arguments for each adjacent test directly from the two tables. -/
namespace FlatnessBits.FlagWire
open Polynomial Conforti96 RationalOrthogonal RationalAdjacent WordTableLimit RawCanonical
open MatrixProbe Stream TableSlice
open EncodingSize (rationalVector)
variable {n : ℕ}

def triple (j k : Fin n) := program (row n j.val ⊙ₛ row n (n+j.val) ⊙ₛ row n (n+k.val))

theorem triple_spec (A T : Table n) (j k : Fin n) :
    let xs := encode A ++ encode T
    ∃ t, run (triple j k) xs (15*xs.length+4) =
      some (rationals (A j) ++ (rationals (T j) ++ rationals (T k)),t) ∧ t ≤ 15*xs.length+4 := by
  have a := FractionTape.left (MatrixPackets.at_index A j) (List.ofFn T)
  have b := FractionTape.right (MatrixPackets.at_index T j) (List.ofFn A)
  have c := FractionTape.right (MatrixPackets.at_index T k) (List.ofFn A)
  rw [List.length_ofFn] at b c
  have h := ((row_spec a []).seq ((row_spec b []).seq (row_spec c []))).finish
  rw [List.append_nil,List.flatMap_append] at h
  rw [columns_order,columns_order]
  have s (l : ℕ) : 1+(5*l+1+((5*l+1)+(5*l+1))) = 15*l+4 := by omega
  rw [s] at h
  exact h

def inspect (i : Fin (n-1)) (xs : Bits) : Option (Bool × ℕ) := do
  let (ys,a) ← IndexedCode.evalCode (triple (right n i) (left n i)) xs (15*xs.length+4)
  let (x,s,b) ← ReadSystem.many ReducedInput.fraction n ys
  let (z,r,c) ← ReadSystem.many ReducedInput.fraction n s
  let (y,[],d) ← ReadSystem.many ReducedInput.fraction n r | none
  let (q,t) ← WordOrthogonalRatio.run x y
  let (f,u) ← ReducedValue.eval (WordAdjacent.opposite q)
  let (v,h) ← WordOrthogonalStep.run z y f
  let (e,w) ← WordNormCompare.run v y
  return (e,a+b+c+d+(t+u+h+w))

noncomputable def parseCost : Polynomial ℕ := (3*X)*ReducedInput.limit.comp (3*X)

theorem parse {x : Vec n} {s : ℕ} (tail : Bits)
    (hx : rationalVector x ≤ s) :
    ∃ t, ReadSystem.many ReducedInput.fraction n (rationals x ++ tail) =
      some (x,tail,t) ∧ t ≤ parseCost.eval s := by
  have hq : PolyReader.Reads ReducedInput.fraction rational ReducedInput.limit := by
    intro q ys
    obtain ⟨t,ht,hb⟩ := ReducedInput.polynomial q ys
    exact ⟨t,ht,hb.trans (Nat.le_mul_of_pos_left _ (by rw [rational_length]; omega))⟩
  have hv : PolyReader.Reads (ReadSystem.many ReducedInput.fraction n) (@rationals n)
      ReducedInput.limit := PolyReader.many_spec hq n
  obtain ⟨t,he,ht⟩ := hv x tail
  have h : (rationals x).length ≤ 3*s := by
    rw [rationals_length]
    have := vector_size_ge x
    omega
  refine ⟨t,he,ht.trans ?_⟩
  simp only [parseCost,eval_comp,eval_X,eval_mul,eval_ofNat]
  exact Nat.mul_le_mul h (evalMono _ h)

theorem check : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (B : RationalBasis d) (U : Change d)
    (i : Fin (d-1)), ∃ t, inspect (n := d) i (encode (columns B U) ++ encode (orth B U)) =
      some (bad B U i,t) ∧ t ≤ p.eval (size (columns B U)+size (orth B U)) := by
  obtain ⟨p,hp⟩ := WordAdjacentLimit.check_bound
  refine ⟨15*(2*TableWire.memory)+4+parseCost+parseCost+parseCost+p,?_⟩
  intro d B U i
  let A := columns B U
  let T := orth B U
  let j := right d i
  let k := left d i
  let L := size A+size T
  have hx : rationalVector (A j) ≤ L := (entry A j).trans (Nat.le_add_right _ _)
  have hz : rationalVector (T j) ≤ L := (entry T j).trans (Nat.le_add_left _ _)
  have hy : rationalVector (T k) ≤ L := (entry T k).trans (Nat.le_add_left _ _)
  obtain ⟨a,ha,ba⟩ := triple_spec A T j k
  obtain ⟨b,hb,bb⟩ := parse (rationals (T j) ++ rationals (T k)) hx
  obtain ⟨c,hc,bc⟩ := parse (rationals (T k)) hz
  obtain ⟨r,hr,br⟩ := parse [] hy
  rw [List.append_nil] at hr
  refine ⟨a+b+c+r+WordAdjacent.inspectCost A T i,?_,?_⟩
  · change inspect (n := d) i (encode A ++ encode T) = _
    simp only [j,k] at ha hb hc hr
    simp only [inspect,IndexedCode.exact_run,ha,Option.bind_eq_bind,
      Option.bind_some,hb,hc,hr]
    have h := WordAdjacent.inspect_spec B U i
    change WordAdjacent.inspect A T i = _ at h
    have he := congrArg (Option.map (fun z : Bool × ℕ ↦ (z.1,a+b+c+r+z.2))) h
    simp only [WordAdjacent.inspect,Option.map_some] at he
    simp only [WordOrthogonalRatio.execution,Option.bind_eq_bind,Option.bind_some,
      ReducedValue.execution,WordOrthogonalStep.execution,WordNormCompare.execution,
      Option.pure_def,Option.map_some] at he ⊢
    exact he
  · rw [eval_add,eval_add,eval_add,eval_add,eval_add,eval_mul,eval_ofNat,eval_ofNat]
    have h := ba.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 15 (TableWire.pair_length A T)) 4)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h bb) bc) br)
      (hp _ _ _ L hx hz hy)

open PrintedRun MatrixWrite
variable (B : RationalBasis n) (U : Change n)

def tape (n : ℕ) (xs : Bits) (endWord : Bits × ℕ) : List (Fin (n-1)) → Option (Bits × ℕ)
  | [] => some endWord
  | i::is => do
    let (b,t) ← inspect (n := n) i xs
    let rest ← tape n xs endWord is
    return WireWriter.join ([b],t) rest

theorem written : ∃ q : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (V : Change d)
    (is : List (Fin (d-1))), ∃ t,
    tape d (encode (columns A V) ++ encode (orth A V)) (emit V) is =
      some (is.map (bad A V) ++ enc V,t) ∧
    t ≤ (emit V).2 + is.length *
      (q.eval (size (columns A V) + size (orth A V)) + (2*(1+(is.length+(enc V).length))+3)) := by
  obtain ⟨q,hq⟩ := check
  refine ⟨q,?_⟩
  intro d A V is
  induction is with
  | nil =>
    refine ⟨(emit V).2,?_,by simp⟩
    exact congrArg some (WriteLoop.emit_bound V le_rfl).1
  | cons i is ih =>
    obtain ⟨t,ht,bt⟩ := hq A V i
    obtain ⟨u,hu,bu⟩ := ih
    refine ⟨t+u+(2*(1+(is.length+(enc V).length))+3),?_,?_⟩
    · simp only [tape,ht,Option.bind_eq_bind,Option.bind_some,hu,
        Option.pure_def,WireWriter.join_eq,QueueFields.cat_spec,List.length_append,List.length_map,
        List.map_cons,List.cons_append,List.nil_append,List.length_cons,List.length_nil]
    · let s := size (columns A V) + size (orth A V)
      let f := fun m ↦ q.eval s + (2*(1+(m+(enc V).length))+3)
      have hm := Nat.mul_le_mul_left is.length (show f is.length ≤ f (is.length+1) by
        unfold f; omega)
      rw [List.length_cons,Nat.succ_mul is.length]
      unfold f s at hm
      omega

def prepare : Option (Bits × ℕ) := do
  let (xs,t) ← TableWire.prepare B U ColumnWire.trialLimit
  let (ys,u) ← tape n xs (emit U) (List.finRange (n-1))
  return (ys,t+u)

theorem budget : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (V : Change d),
    ∃ t, prepare A V = some (FlagExchange.source A V,t) ∧
      t ≤ p.eval (A.encodingSize+RestoreSize.matrixSize V) := by
  obtain ⟨a,ha⟩ := TableWire.prepared
  obtain ⟨b,hb⟩ := TableWire.sizes
  obtain ⟨q,hq⟩ := written
  let z := (QueueBuild.limit SignedOutput.bound).comp (2*X)
  let f := q.comp b + (2*(1+(X+2*X))+3)
  refine ⟨a+(z+X*f),?_⟩
  intro d A V
  obtain ⟨t,ht,bt⟩ := ha A V ColumnWire.trialLimit
  obtain ⟨u,hu,bu⟩ := hq A V (List.finRange (d-1))
  refine ⟨t+u,?_,?_⟩
  · simp only [prepare,ht,Option.bind_eq_bind,Option.bind_some,hu,Option.pure_def]
    rfl
  · let s := A.encodingSize + RestoreSize.matrixSize V
    have hn : d ≤ s := (PrintedLength.dimension A).trans (Nat.le_add_right _ _)
    have hs : RestoreSize.matrixSize V ≤ s := Nat.le_add_left _ _
    have hl : (enc V).length ≤ 2*s := by rw [MatrixWrite.length]; omega
    have he : (emit V).2 ≤ z.eval s := by
      simp only [z,eval_comp,eval_mul,eval_ofNat,eval_X]
      exact (WriteLoop.emit_bound V hs).2
    rw [eval_add,eval_add,eval_mul,eval_X]
    refine Nat.add_le_add bt (bu.trans ?_)
    rw [List.length_finRange]
    refine Nat.add_le_add he (Nat.mul_le_mul (by unfold s at *; omega) ?_)
    simp only [f,eval_add,eval_comp,eval_mul,eval_X,eval_ofNat,eval_one]
    exact Nat.add_le_add (evalMono _ (hb A V)) (by unfold s at *; omega)

def before :=
  ((prepare B U).get (by
    obtain ⟨_,h⟩ := budget
    obtain ⟨_,he,_⟩ := h B U
    rw [he]; rfl)).2

theorem prepared : prepare B U = some (FlagExchange.source B U,before B U) := by
  obtain ⟨_,h⟩ := budget
  obtain ⟨_,he,_⟩ := h B U
  simp only [before,he]
  rfl

def run : Option (Bits × Bool × ℕ) := do
  let (xs,t) ← prepare B U
  let (b::ys,u) ← IndexedCode.compute (FlagExchange.machine n) xs | none
  return (ys,b,t+u)

def cost := before B U + FlagExchange.ticks B U

theorem stopped (h : pick B U = none) :
    run B U = some (enc U,false,cost B U) := by
  simp only [run,prepared,Option.bind_eq_bind,Option.bind_some,FlagExchange.execution,h,
    FlagExchange.output,Option.pure_def,cost]

theorem exchanged (i : Fin (n-1)) (h : pick B U = some i) :
    run B U = some (enc (interchange U i),true,cost B U) := by
  simp only [run,prepared,Option.bind_eq_bind,Option.bind_some,FlagExchange.execution,h,
    FlagExchange.output,Option.pure_def,cost]

theorem longer (h : pick B U = none) : (enc U).length < cost B U := by
  unfold cost FlagExchange.ticks
  rw [h,FlagExchange.work]
  omega

theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (V : Change d),
    cost A V ≤ p.eval (A.encodingSize+RestoreSize.matrixSize V) := by
  obtain ⟨p,hp⟩ := budget
  refine ⟨p+(6*(X+2*X)+3),?_⟩
  intro d A V
  obtain ⟨t,he,ht⟩ := hp A V
  rw [prepared,Option.some.injEq,Prod.mk.injEq] at he
  have hn := PrintedLength.dimension A
  have hz := FlagExchange.bound A V
  rw [FlagExchange.length,MatrixWrite.length] at hz
  simp only [cost,eval_add,eval_mul,eval_ofNat,eval_X]
  omega

end FlatnessBits.FlagWire
