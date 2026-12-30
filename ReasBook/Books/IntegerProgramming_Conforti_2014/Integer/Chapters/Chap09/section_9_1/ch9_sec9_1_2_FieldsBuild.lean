/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FieldsRows

/-! Reconstruct orthogonal tables using only the encoded state between steps. -/
namespace FlatnessBits.FieldsBuild
open Conforti96 RationalOrthogonal WordTableLimit RawCanonical Polynomial
open TableWire (store store_spec storeCost memory zero zero_spec length pair_length sizes)
open WordOrthogonalTable (scanCost columnCost)
variable {n : ℕ}

/-- The proof is erased. Only the encoded bits are carried between iterations. -/
def Tape (n : ℕ) := {xs : Bits // ∃ A : Table n, xs = encode A}
def source (A : Table n) : Tape n := ⟨encode A,A,rfl⟩

def Made (n : ℕ) (r : Option (Bits × ℕ)) :=
  ∃ (A : Table n) (t : ℕ), r = some (encode A,t)

def wrap (n : ℕ) (r : Option (Bits × ℕ)) (h : Made n r) : Tape n × ℕ :=
  let z := r.get (by obtain ⟨_,_,e⟩ := h; rw [e]; rfl)
  (⟨z.1,by
    obtain ⟨A,t,e⟩ := h
    exact ⟨A,congrArg Prod.fst (Option.get_of_eq_some _ e)⟩⟩,z.2)

theorem wrapped {A : Table n} {t : ℕ} {r : Option (Bits × ℕ)}
    (e : r = some (encode A,t)) (h : Made n r) : wrap n r h = (source A,t) := by
  subst r; rfl

theorem readable (i : Fin n) (xs : Tape n) : FieldsPair.Ready n (TableSlice.extract i xs.val) := by
  obtain ⟨xs,T,rfl⟩ := xs
  obtain ⟨t,e,_⟩ := TableSlice.read_spec T i []
  rw [List.append_nil] at e
  exact ⟨T i,[],t,by rw [List.append_nil,TableSlice.extract,IndexedCode.exact_run]; exact e⟩

def fetch (i : Fin n) (xs : Tape n) : Option (Vec n × ℕ) :=
  let y := FieldsPair.consume n (TableSlice.extract i xs.val) (readable i xs)
  some (y.1,y.2.2)

noncomputable def readCost : Polynomial ℕ := 2+5*(2*X+X*X)+42*X

theorem fetch_spec (T : Table n) (i : Fin n) :
    ∃ t, fetch i (source T) = some (T i,t) ∧ t ≤ readCost.eval (size T) := by
  obtain ⟨t,e,ht⟩ := TableSlice.read_spec T i []
  rw [List.append_nil] at e ht
  have he : TableSlice.extract i (source T).val = some (rationals (T i) ++ [],t) := by
    rw [List.append_nil,TableSlice.extract,IndexedCode.exact_run]
    exact e
  refine ⟨t+FieldReader.rowCost (T i),?_,?_⟩
  · have eq : FieldsPair.consume n (TableSlice.extract i (source T).val)
        (readable i (source T)) = (T i,[],t+FieldReader.rowCost (T i)) := by
      suffices ∀ h, FieldsPair.consume n (TableSlice.extract i (source T).val) h =
        (T i,[],t+FieldReader.rowCost (T i)) from this _
      rw [he]
      exact FieldsPair.consumed _ _ _
    simp only [fetch,eq]
  · have h := TableUniform.dimension T
    have := Nat.mul_le_mul h h
    have hb := (FieldReader.vector_bound (T i)).trans (Nat.mul_le_mul_left _ (entry T i))
    rw [length] at ht
    simp only [readCost,eval_add,eval_mul,eval_ofNat,eval_X]
    omega

def scan (x : Vec n) (ys : Tape n) : List (Fin n) → Vec n → Option (Vec n × ℕ)
  | [], r => some (r,0)
  | i::is, r => do
    let (y,a) ← fetch i ys
    let (q,t) ← WordOrthogonalRatio.run x y
    let (s,u) ← WordOrthogonalStep.run r y q
    let (v,w) ← scan x ys is s
    return (v,a+t+u+w)

theorem scan_spec (x : Vec n) (T : Table n) (is : List (Fin n)) (r : Vec n)
    (h : is.Nodup) : ∃ t, scan x (source T) is r =
      some (r - ∑ i ∈ is.toFinset, ratio x (T i) • T i,t) ∧
      t ≤ scanCost x T is r + is.length * readCost.eval (size T) := by
  induction is generalizing r with
  | nil => exact ⟨0,by simp [scan],Nat.zero_le _⟩
  | cons i is ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp h
    have hn : i ∉ is.toFinset := by simpa using hi
    obtain ⟨a,ha,ba⟩ := fetch_spec T i
    obtain ⟨w,hw,bw⟩ := ih (r - ratio x (T i) • T i) hs
    let q := ratio x (T i)
    refine ⟨a+WordOrthogonalRatio.cost x (T i)+WordOrthogonalStep.cost r (T i) q+w,?_,?_⟩
    · unfold ratio at hw
      simp only [scan,ha,Option.bind_eq_bind,Option.bind_some,WordOrthogonalRatio.execution,
        WordOrthogonalStep.execution,q,ratio,hw,List.toFinset_cons,Finset.sum_insert hn,
        sub_add_eq_sub_sub,Option.pure_def]
    · rw [scanCost,List.length_cons,Nat.succ_mul]
      unfold q
      omega

def next (j : Fin n) (xs ys : Tape n) : Option (Bits × ℕ) := do
  let (x,a) ← fetch j xs
  let (v,t) ← scan x ys ((Finset.Iio j).sort (· ≤ ·)) x
  let (zs,u) ← store j v ys.val
  return (zs,a+t+u)

theorem next_spec : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (A T : Table n) (j : Fin n),
    ∃ t, next j (source A) (source T) =
      some (encode (Function.update T j (residual (A j) T j)),t) ∧
    t ≤ p.eval (size A+size T) := by
  obtain ⟨p,hp⟩ := ScanUniform.uniform
  refine ⟨readCost + (p+X*readCost) + storeCost.comp (p+X),?_⟩
  intro n A T j
  let l := size A+size T
  have ha : size A ≤ l := Nat.le_add_right _ _
  have hb : size T ≤ l := Nat.le_add_left _ _
  have hr := (hp (A j) T j).trans (evalMono p (Nat.add_le_add_right (entry A j) (size T)))
  obtain ⟨a,he,hu⟩ := fetch_spec A j
  obtain ⟨t,ht,hv⟩ := scan_spec (A j) T ((Finset.Iio j).sort (· ≤ ·)) (A j) (Finset.sort_nodup _ _)
  rw [Finset.sort_toFinset] at ht
  change scan _ _ _ _ = some (residual (A j) T j,t) at ht
  obtain ⟨u,hz,hw⟩ := store_spec j (residual (A j) T j) T
  refine ⟨a+t+u,?_,?_⟩
  · simp only [next,he,ht,show (source T).val = encode T from rfl,hz,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · have hi : ((Finset.Iio j).sort (· ≤ ·)).length ≤ l := by
      rw [Finset.length_sort]
      exact (Finset.card_le_univ _).trans (by simpa using (TableUniform.dimension A).trans ha)
    simp only [eval_add,eval_comp,eval_mul,eval_X]
    exact Nat.add_le_add (Nat.add_le_add (hu.trans (evalMono _ ha))
      (hv.trans (Nat.add_le_add ((Nat.le_add_right _ _).trans hr)
        (Nat.mul_le_mul hi (evalMono _ hb)))))
      (hw.trans (evalMono _ (Nat.add_le_add ((Nat.le_add_left _ _).trans hr) hb)))

theorem stepped (j : Fin n) (xs ys : Tape n) : Made n (next j xs ys) := by
  obtain ⟨_,A,rfl⟩ := xs
  obtain ⟨_,T,rfl⟩ := ys
  obtain ⟨_,h⟩ := next_spec
  obtain ⟨_,e,_⟩ := h A T j
  exact ⟨_,_,e⟩

def step (j : Fin n) (xs ys : Tape n) := wrap n (next j xs ys) (stepped j xs ys)

theorem step_spec : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A T : Table d) (j : Fin d),
    ∃ t, step j (source A) (source T) =
      (source (Function.update T j (residual (A j) T j)),t) ∧
    t ≤ p.eval (size A+size T) := by
  obtain ⟨p,h⟩ := next_spec
  refine ⟨p,?_⟩
  intro d A T j
  obtain ⟨t,e,b⟩ := h A T j
  exact ⟨t,wrapped e _,b⟩

def init (n : ℕ) := wrap n (some (zero n)) (by
  obtain ⟨t,e,_⟩ := zero_spec n
  exact ⟨0,t,congrArg some e⟩)

def build (xs : Tape n) : ℕ → Tape n × ℕ
  | 0 => init n
  | m+1 =>
    let z := build xs m
    if h : m < n then
      let w := step ⟨m,h⟩ xs z.1
      (w.1,z.2+w.2)
    else z

theorem prefix_bound : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (A : Table n) (m : ℕ),
    ∃ t, build (source A) m = (source (table A m),t) ∧ t ≤ p.eval (size A) := by
  obtain ⟨p,hp⟩ := TableUniform.prefix_size
  obtain ⟨q,hq⟩ := step_spec
  let b := (QueueBuild.limit QueueSystem.entryBound).comp (2*p+X*X)
  let r := q.comp (X+p)
  refine ⟨b + X*r,?_⟩
  intro n A m
  have hd := TableUniform.dimension A
  rw [eval_add,eval_mul,eval_X]
  suffices ∃ t, build (source A) m = (source (table A m),t) ∧
      t ≤ b.eval (size A) + min m n * r.eval (size A) by
    obtain ⟨t,he,ht⟩ := this
    exact ⟨t,he,ht.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ ((min_le_right _ _).trans hd)) _)⟩
  induction m with
  | zero =>
    obtain ⟨t,he,ht⟩ := zero_spec n
    refine ⟨t,?_,?_⟩
    · rw [build,table]; exact wrapped (congrArg some he) _
    simp only [min_eq_left (Nat.zero_le n),Nat.zero_mul,Nat.add_zero,b,eval_comp,
      eval_add,eval_mul,eval_ofNat,eval_X]
    apply ht.trans
    apply evalMono
    rw [length]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hp A 0)) (Nat.mul_le_mul hd hd)
  | succ m ih =>
    obtain ⟨t,he,ht⟩ := ih
    by_cases h : m < n
    · let j : Fin n := ⟨m,h⟩
      obtain ⟨u,hf,hu⟩ := hq A (table A m) j
      refine ⟨t+u,?_,?_⟩
      · simp only [j] at hf
        simp only [build,he,dif_pos h,hf,table]
      · rw [min_eq_left h.le] at ht
        rw [min_eq_left h,Nat.succ_mul,← Nat.add_assoc]
        refine Nat.add_le_add ht (hu.trans ?_)
        rw [show r.eval (size A) = q.eval (size A+p.eval (size A)) by simp [r]]
        exact evalMono _ (Nat.add_le_add_left (hp A m) _)
    · rw [min_eq_right (by omega : n ≤ m)] at ht
      rw [min_eq_right (by omega : n ≤ m+1)]
      exact ⟨t,by simp [build,he,table,h],ht⟩


def input (B : RationalBasis n) (U : Change n) (cap : ℕ) :=
  wrap n (RawCanonical.write B U cap) (by
    obtain ⟨_,h⟩ := RawCanonical.written
    obtain ⟨t,e,_⟩ := h B U cap
    rw [← columns_order] at e
    exact ⟨_,_,e⟩)

def prepare (B : RationalBasis n) (U : Change n) (cap : ℕ) : Option (Bits × ℕ) :=
  let a := input B U cap
  let b := build a.1 n
  some (WireJoin.left a.1.val b.1.val [] (a.2+b.2))

theorem prepared : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (B : RationalBasis d) (U : Change d)
    (cap : ℕ), ∃ t, prepare B U cap =
      some (encode (columns B U) ++ encode (orth B U),t) ∧
      t ≤ p.eval (B.encodingSize + RestoreSize.matrixSize U) := by
  obtain ⟨a,ha⟩ := RawCanonical.written
  obtain ⟨b,hb⟩ := prefix_bound
  obtain ⟨p,hp⟩ := sizes
  refine ⟨a+b.comp p+2*(2*memory).comp p+3,?_⟩
  intro d B U cap
  obtain ⟨t,ht,_,h⟩ := ha B U cap
  rw [← columns_order] at ht
  obtain ⟨u,hu,hc⟩ := hb (columns B U) d
  let xs := encode (columns B U)
  let ys := encode (orth B U)
  refine ⟨t+u+2*(xs.length+ys.length)+3,?_,?_⟩
  · have eq : input B U cap = (source (columns B U),t) := wrapped ht _
    simp only [prepare,eq,hu,show ∀ A : Table d, (source A).val = encode A from fun _ ↦ rfl,
      WireJoin.result,List.reverse_nil,List.nil_append,xs,ys,orth]
  · have hl := (pair_length (columns B U) (orth B U)).trans (evalMono _ (hp B U))
    rw [List.length_append] at hl
    rw [eval_add,eval_add,eval_add,eval_comp,eval_mul,eval_comp,eval_ofNat,eval_ofNat]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h
      (hc.trans (evalMono _ ((Nat.le_add_right _ _).trans (hp B U))))) (Nat.mul_le_mul_left _ hl)) _

end FlatnessBits.FieldsBuild
