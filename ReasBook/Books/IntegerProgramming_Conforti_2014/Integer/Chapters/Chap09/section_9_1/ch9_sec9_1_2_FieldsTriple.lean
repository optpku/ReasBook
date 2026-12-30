/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FieldsPair
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FlagWire

/-! Read the three rows for each adjacent test on the encoded tables. -/
namespace FlatnessBits.FieldsTriple
open Conforti96 RationalOrthogonal RationalAdjacent FieldReader FieldsPair Polynomial
open WordTableLimit RawCanonical
open EncodingSize (rationalVector)
variable {n : ℕ}

def Three (n : ℕ) (r : Option (Bits × ℕ)) :=
  ∃ (x z y : Vec n) (t : ℕ), r = some (rationals x ++ (rationals z ++ rationals y),t)

def headRow (n : ℕ) (r : Option (Bits × ℕ)) (h : Three n r) :=
  consume n r (by
    obtain ⟨x,z,y,t,e⟩ := h
    exact ⟨x,rationals z ++ rationals y,t,e⟩)

theorem head_spec (x z y : Vec n) (t : ℕ)
    (h : Three n (some (rationals x ++ (rationals z ++ rationals y),t))) :
    headRow n (some (rationals x ++ (rationals z ++ rationals y),t)) h =
      (x,rationals z ++ rationals y,t+rowCost x) := consumed _ _ _ _

def rows (n : ℕ) (r : Option (Bits × ℕ)) (h : Three n r) : Vec n × Vec n × Vec n × ℕ :=
  let a := headRow n r h
  let b := both n (some a.2) (by
    obtain ⟨x,z,y,t,rfl⟩ := h
    refine ⟨z,y,t+rowCost x,?_⟩
    simp only [a,head_spec])
  (a.1,b)

theorem rows_spec (x z y : Vec n) (t : ℕ)
    (h : Three n (some (rationals x ++ (rationals z ++ rationals y),t))) :
    rows n (some (rationals x ++ (rationals z ++ rationals y),t)) h =
      (x,z,y,t+rowCost x+rowCost z+rowCost y) := by
  simp only [rows,head_spec,both_spec]

def Tables (n : ℕ) (xs : Bits) := ∃ A T : Table n, xs = encode A ++ encode T

def retrieve3 (i : Fin (n-1)) (xs : Bits) :=
  IndexedCode.evalCode (FlagWire.triple (right n i) (left n i)) xs (15*xs.length+4)

theorem good (i : Fin (n-1)) (xs : Bits) (h : Tables n xs) :
    Three n (retrieve3 (n := n) i xs) := by
  obtain ⟨A,T,rfl⟩ := h
  obtain ⟨t,e,_⟩ := FlagWire.triple_spec A T (right n i) (left n i)
  rw [retrieve3,IndexedCode.exact_run,e]
  exact ⟨_,_,_,_,rfl⟩

def checkRows (n : ℕ) (r : Option (Bits × ℕ)) (h : Three n r) : Option (Bool × ℕ) := do
  let (x,z,y,a) := rows n r h
  let (q,t) ← WordOrthogonalRatio.run x y
  let (f,u) ← ReducedValue.eval (WordAdjacent.opposite q)
  let (v,c) ← WordOrthogonalStep.run z y f
  let (e,w) ← WordNormCompare.run v y
  return (e,a+(t+u+c+w))

def inspect (i : Fin (n-1)) (xs : Bits) (h : Tables n xs) :=
  checkRows n (retrieve3 (n := n) i xs) (good i xs h)

theorem check : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (B : RationalBasis d) (U : Change d)
    (i : Fin (d-1)), ∃ t, inspect (n := d) i (encode (columns B U) ++ encode (orth B U))
      ⟨_,_,rfl⟩ = some (bad B U i,t) ∧
        t ≤ p.eval (size (columns B U)+size (orth B U)) := by
  obtain ⟨p,hp⟩ := WordAdjacentLimit.check_bound
  refine ⟨15*(2*TableWire.memory)+4+126*X+p,?_⟩
  intro d B U i
  let A := columns B U
  let T := orth B U
  let j := right d i
  let k := left d i
  let L := size A+size T
  have hx : rationalVector (A j) ≤ L := (entry A j).trans (Nat.le_add_right _ _)
  have hz : rationalVector (T j) ≤ L := (entry T j).trans (Nat.le_add_left _ _)
  have hy : rationalVector (T k) ≤ L := (entry T k).trans (Nat.le_add_left _ _)
  obtain ⟨a,ha,ba⟩ := FlagWire.triple_spec A T j k
  let s := a+rowCost (A j)+rowCost (T j)+rowCost (T k)
  refine ⟨s+WordAdjacent.inspectCost A T i,?_,?_⟩
  · suffices ∀ g : Three d (retrieve3 (n := d) i (encode A ++ encode T)),
        checkRows d (retrieve3 (n := d) i (encode A ++ encode T)) g =
          some (bad B U i,s+WordAdjacent.inspectCost A T i) from this _
    dsimp only [j,k] at ha
    rw [retrieve3,IndexedCode.exact_run,ha]
    intro g
    have h := WordAdjacent.inspect_spec B U i
    change WordAdjacent.inspect A T i = _ at h
    have he := congrArg (Option.map (fun z : Bool × ℕ ↦ (z.1,s+z.2))) h
    simp only [WordAdjacent.inspect,Option.map_some] at he
    simp only [checkRows,rows_spec,WordOrthogonalRatio.execution,Option.bind_eq_bind,
      Option.bind_some,ReducedValue.execution,WordOrthogonalStep.execution,
      WordNormCompare.execution,Option.pure_def,Option.map_some] at he ⊢
    exact he
  · change _ ≤ Polynomial.eval L _
    rw [eval_add,eval_add,eval_add,eval_mul,eval_ofNat,eval_ofNat,eval_mul,eval_ofNat,eval_mul,eval_ofNat,eval_X]
    apply Nat.add_le_add _ (hp _ _ _ L hx hz hy)
    have h := ba.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 15 (TableWire.pair_length A T)) 4)
    have h₁ := vector_bound (A j)
    have h₂ := vector_bound (T j)
    have h₃ := vector_bound (T k)
    rw [eval_mul,eval_ofNat] at h
    unfold s L at *
    omega

open PrintedRun MatrixWrite
variable (B : RationalBasis n) (U : Change n)

def tape (n : ℕ) (xs : Bits) (g : Tables n xs) (endWord : Bits × ℕ) : List (Fin (n-1)) → Option (Bits × ℕ)
  | [] => some endWord
  | i::is => do
    let (b,t) ← inspect (n := n) i xs g
    let rest ← tape n xs g endWord is
    return WireWriter.join ([b],t) rest

theorem written : ∃ q : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (V : Change d)
    (is : List (Fin (d-1))), ∃ t,
    tape d (encode (columns A V) ++ encode (orth A V)) ⟨_,_,rfl⟩ (emit V) is =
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


def preparedInput :=
  (FieldsBuild.prepare B U ColumnWire.trialLimit).get (by
    obtain ⟨_,h⟩ := FieldsBuild.prepared
    obtain ⟨_,e,_⟩ := h B U ColumnWire.trialLimit
    rw [e]; rfl)

theorem preparedInput_spec {t : ℕ} (e : FieldsBuild.prepare B U ColumnWire.trialLimit =
    some (encode (columns B U) ++ encode (orth B U),t)) :
    preparedInput B U = (encode (columns B U) ++ encode (orth B U),t) :=
  Option.get_of_eq_some _ e

theorem tables (B : RationalBasis n) (U : Change n) : Tables n (preparedInput B U).1 := by
  obtain ⟨_,h⟩ := FieldsBuild.prepared
  obtain ⟨_,e,_⟩ := h B U ColumnWire.trialLimit
  rw [preparedInput_spec _ _ e]
  exact ⟨_,_,rfl⟩

def prepare : Option (Bits × ℕ) := do
  let a := preparedInput B U
  let (ys,u) ← tape n a.1 (tables B U) (emit U) (List.finRange (n-1))
  return (ys,a.2+u)

theorem budget : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (V : Change d),
    ∃ t, prepare A V = some (FlagExchange.source A V,t) ∧
      t ≤ p.eval (A.encodingSize+RestoreSize.matrixSize V) := by
  obtain ⟨a,ha⟩ := FieldsBuild.prepared
  obtain ⟨b,hb⟩ := TableWire.sizes
  obtain ⟨q,hq⟩ := written
  let z := (QueueBuild.limit SignedOutput.bound).comp (2*X)
  let f := q.comp b + (2*(1+(X+2*X))+3)
  refine ⟨a+(z+X*f),?_⟩
  intro d A V
  obtain ⟨t,ht,bt⟩ := ha A V ColumnWire.trialLimit
  obtain ⟨u,hu,bu⟩ := hq A V (List.finRange (d-1))
  refine ⟨t+u,?_,?_⟩
  · suffices ∀ g : Tables d (preparedInput A V).1,
        (do
          let (ys,z) ← tape d (preparedInput A V).1 g (emit V) (List.finRange (d-1))
          pure (ys,(preparedInput A V).2+z)) =
          some (FlagExchange.source A V,t+u) from this _
    rw [preparedInput_spec _ _ ht]
    intro g
    simp only [hu,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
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

end FlatnessBits.FieldsTriple
