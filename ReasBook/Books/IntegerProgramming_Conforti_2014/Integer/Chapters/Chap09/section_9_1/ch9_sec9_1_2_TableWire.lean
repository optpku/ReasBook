/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TableSlice
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TableUniform

/-! Compute the orthogonal table on encoded rows and retrieve both coefficient arguments. -/
namespace FlatnessBits.TableWire
open Polynomial Conforti96 RationalOrthogonal WordTableLimit RawCanonical
open EncodingSize (rationalVector)
open WordOrthogonalTable (scanCost columnCost)
variable {n : ℕ}

theorem length (T : Table n) : (encode T).length = 2*size T+n*n := by
  rw [columns_order,flat_length]
  simp only [rationals_length,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,size]

def fetch (i : Fin n) (xs : Bits) : Option (Vec n × ℕ) := do
  let (ys,t) ← TableSlice.extract i xs
  let (v,[],u) ← ReadSystem.many ReducedInput.fraction n ys | none
  return (v,t+u)

noncomputable def readCost : Polynomial ℕ :=
  2+5*(2*X+X*X)+(3*X)*ReducedInput.limit.comp (3*X)

theorem fetch_spec (T : Table n) (i : Fin n) :
    ∃ t, fetch i (encode T) = some (T i,t) ∧ t ≤ readCost.eval (size T) := by
  have hq : PolyReader.Reads ReducedInput.fraction rational ReducedInput.limit := by
    intro q ys
    obtain ⟨t,ht,hb⟩ := ReducedInput.polynomial q ys
    exact ⟨t,ht,hb.trans (Nat.le_mul_of_pos_left _ (by rw [rational_length]; omega))⟩
  have hv : PolyReader.Reads (ReadSystem.many ReducedInput.fraction n) (@rationals n)
      ReducedInput.limit := PolyReader.many_spec hq n
  obtain ⟨t,he,ht⟩ := TableSlice.read_spec T i []
  obtain ⟨u,hf,hu⟩ := hv (T i) []
  rw [List.append_nil] at he ht hf
  refine ⟨t+u,?_,?_⟩
  · simp only [fetch,TableSlice.extract,IndexedCode.exact_run,he,Option.bind_eq_bind,
      Option.bind_some,hf,Option.pure_def]
  · have hn := TableUniform.dimension T
    have hl : (rationals (T i)).length ≤ 3*size T := by
      rw [rationals_length]
      have := entry T i
      omega
    have hs := Nat.mul_le_mul hn hn
    rw [length] at ht
    simp only [readCost,eval_add,eval_mul,eval_ofNat,eval_X,eval_comp]
    exact Nat.add_le_add (by omega) (hu.trans (Nat.mul_le_mul hl (evalMono _ hl)))

def scan (x : Vec n) (ys : Bits) : List (Fin n) → Vec n → Option (Vec n × ℕ)
  | [], r => some (r,0)
  | i::is, r => do
    let (y,a) ← fetch i ys
    let (q,t) ← WordOrthogonalRatio.run x y
    let (s,u) ← WordOrthogonalStep.run r y q
    let (v,w) ← scan x ys is s
    return (v,a+t+u+w)

theorem scan_spec (x : Vec n) (T : Table n) (is : List (Fin n)) (r : Vec n)
    (h : is.Nodup) : ∃ t, scan x (encode T) is r =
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

def store (j : Fin n) (v : Vec n) (ys : Bits) : Option (Bits × ℕ) := do
  let a := WireWriter.collect WireWriter.entry (List.ofFn v)
  let (xs,t) := WireJoin.left a.1 ys [] a.2
  let (zs,u) ← IndexedCode.evalCode (TableSlice.replace j) xs (1+n*(5*xs.length+1))
  return (zs,t+u)

noncomputable def memory : Polynomial ℕ := 3*X+X*X
noncomputable def storeCost : Polynomial ℕ :=
  (QueueBuild.limit QueueSystem.entryBound).comp (3*X) + 2*memory + 4 + X*(5*memory+1)

theorem store_spec (j : Fin n) (v : Vec n) (T : Table n) :
    ∃ t, store j v (encode T) = some (encode (Function.update T j v),t) ∧
    t ≤ storeCost.eval (rationalVector v+size T) := by
  obtain ⟨r,hr,hb⟩ := QueueBuild.writes QueueSystem.entry rational QueueSystem.entry_spec
    (by intro q; simp [rational,integer]) (List.ofFn v)
  change QueueBuild.collect QueueSystem.entry (List.ofFn v) = (rationals v,r) at hr
  change r ≤ (QueueBuild.limit QueueSystem.entryBound).eval (rationals v).length at hb
  obtain ⟨u,hu,ht⟩ := TableSlice.replace_spec T j v []
  rw [List.append_nil] at hu ht
  refine ⟨r+2*((rationals v).length+(encode T).length)+3+u,?_,?_⟩
  · simp only [store,WireWriter.collect_eq,WireWriter.entry_eq,hr,WireJoin.result,
      List.reverse_nil,List.nil_append,IndexedCode.exact_run,hu,Option.bind_eq_bind,
      Option.bind_some,Option.pure_def]
  · let l := rationalVector v+size T
    have hn := TableUniform.dimension T
    have hd : n ≤ l := hn.trans (Nat.le_add_left _ _)
    have hl : (rationals v).length ≤ 3*l := by rw [rationals_length]; unfold l; omega
    have hm : (rationals v).length+(encode T).length ≤ memory.eval l := by
      rw [rationals_length,length,memory,eval_add,eval_mul,eval_mul,eval_ofNat,eval_X]
      have := Nat.mul_le_mul hd hd
      unfold l at *
      omega
    rw [List.length_append] at ht
    have hr' := hb.trans (evalMono _ hl)
    have hu' := ht.trans (Nat.add_le_add_left
      (Nat.mul_le_mul hd (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hm) 1)) 1)
    simp only [storeCost,eval_add,eval_comp,eval_mul,eval_X,eval_ofNat,eval_one]
    unfold l at *
    omega

def next (j : Fin n) (xs ys : Bits) : Option (Bits × ℕ) := do
  let (x,a) ← fetch j xs
  let (v,t) ← scan x ys ((Finset.Iio j).sort (· ≤ ·)) x
  let (zs,u) ← store j v ys
  return (zs,a+t+u)

theorem next_spec : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (A T : Table n) (j : Fin n),
    ∃ t, next j (encode A) (encode T) =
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
  · simp only [next,he,ht,hz,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · have hi : ((Finset.Iio j).sort (· ≤ ·)).length ≤ l := by
      rw [Finset.length_sort]
      exact (Finset.card_le_univ _).trans (by simpa using (TableUniform.dimension A).trans ha)
    simp only [eval_add,eval_comp,eval_mul,eval_X]
    exact Nat.add_le_add (Nat.add_le_add (hu.trans (evalMono _ ha))
      (hv.trans (Nat.add_le_add ((Nat.le_add_right _ _).trans hr)
        (Nat.mul_le_mul hi (evalMono _ hb)))))
      (hw.trans (evalMono _ (Nat.add_le_add ((Nat.le_add_left _ _).trans hr) hb)))

def zero (n : ℕ) := WireWriter.collect WireWriter.entry
  ((List.ofFn (0 : Table n)).flatMap List.ofFn)

theorem zero_spec (n : ℕ) : QueueBuild.Writes (zero n) (encode (0 : Table n))
    (QueueBuild.limit QueueSystem.entryBound) := by
  have h := QueueBuild.writes QueueSystem.entry rational QueueSystem.entry_spec
    (by intro q; simp [rational,integer]) ((List.ofFn (0 : Table n)).flatMap List.ofFn)
  rw [List.flatMap_assoc] at h
  rw [zero,WireWriter.collect_eq,WireWriter.entry_eq,columns_order]
  exact h

def build (n : ℕ) (xs : Bits) : ℕ → Option (Bits × ℕ)
  | 0 => some (zero n)
  | m+1 => do
    let (ys,t) ← build n xs m
    if h : m < n then
      let (zs,u) ← next (n := n) ⟨m,h⟩ xs ys
      return (zs,t+u)
    else return (ys,t)

theorem prefix_bound : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (A : Table n) (m : ℕ),
    ∃ t, build n (encode A) m = some (encode (table A m),t) ∧ t ≤ p.eval (size A) := by
  obtain ⟨p,hp⟩ := TableUniform.prefix_size
  obtain ⟨q,hq⟩ := next_spec
  let b := (QueueBuild.limit QueueSystem.entryBound).comp (2*p+X*X)
  let r := q.comp (X+p)
  refine ⟨b + X*r,?_⟩
  intro n A m
  have hd := TableUniform.dimension A
  rw [eval_add,eval_mul,eval_X]
  suffices ∃ t, build n (encode A) m = some (encode (table A m),t) ∧
      t ≤ b.eval (size A) + min m n * r.eval (size A) by
    obtain ⟨t,he,ht⟩ := this
    exact ⟨t,he,ht.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ ((min_le_right _ _).trans hd)) _)⟩
  induction m with
  | zero =>
    obtain ⟨t,he,ht⟩ := zero_spec n
    refine ⟨t,by rw [build,table,he],?_⟩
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
      · simp only [build,he,Option.bind_eq_bind,Option.bind_some,dif_pos h,table,j] at hf ⊢
        rw [hf]
        rfl
      · rw [min_eq_left h.le] at ht
        rw [min_eq_left h,Nat.succ_mul,← Nat.add_assoc]
        refine Nat.add_le_add ht (hu.trans ?_)
        rw [show r.eval (size A) = q.eval (size A+p.eval (size A)) by simp [r]]
        exact evalMono _ (Nat.add_le_add_left (hp A m) _)
    · rw [min_eq_right (by omega : n ≤ m)] at ht
      rw [min_eq_right (by omega : n ≤ m+1)]
      exact ⟨t,by simp [build,he,table,h],ht⟩

def prepare (B : RationalBasis n) (U : Change n) (cap : ℕ) : Option (Bits × ℕ) := do
  let (xs,t) ← RawCanonical.write B U cap
  let (ys,u) ← build n xs n
  return WireJoin.left xs ys [] (t+u)

theorem encoded_size (T : Table n) : (encode T).length ≤ memory.eval (size T) := by
  rw [length,memory,eval_add,eval_mul,eval_mul,eval_X,eval_ofNat]
  have h := TableUniform.dimension T
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul h h)

theorem sizes : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (B : RationalBasis d) (U : Change d),
    size (columns B U)+size (orth B U) ≤ p.eval (B.encodingSize+RestoreSize.matrixSize U) := by
  obtain ⟨p,hp⟩ := TableUniform.prefix_size
  refine ⟨WordBasisColumns.envelope + p.comp WordBasisColumns.envelope,?_⟩
  intro d B U
  have h : size (columns B U) ≤ WordBasisColumns.envelope.eval
      (B.encodingSize + RestoreSize.matrixSize U) :=
    (Nat.le_add_left _ _).trans (WordBasisColumns.bound B U)
  rw [eval_add,eval_comp]
  exact Nat.add_le_add h ((hp _ _).trans (evalMono p h))

theorem pair_length (A T : Table n) :
    (encode A ++ encode T).length ≤ (2*memory).eval (size A+size T) := by
  rw [List.length_append,eval_mul,eval_ofNat,two_mul]
  exact Nat.add_le_add ((encoded_size A).trans (evalMono _ (Nat.le_add_right _ _)))
    ((encoded_size T).trans (evalMono _ (Nat.le_add_left _ _)))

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
  · simp only [prepare,ht,Option.bind_eq_bind,Option.bind_some,hu,Option.pure_def,
      WireJoin.result,List.reverse_nil,List.nil_append,xs,ys,orth]
  · have hl := (pair_length (columns B U) (orth B U)).trans (evalMono _ (hp B U))
    rw [List.length_append] at hl
    rw [eval_add,eval_add,eval_add,eval_comp,eval_mul,eval_comp,eval_ofNat,eval_ofNat]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h
      (hc.trans (evalMono _ ((Nat.le_add_right _ _).trans (hp B U))))) (Nat.mul_le_mul_left _ hl)) _

def project (j k : Fin n) (xs : Bits) : Option (ℚ × ℕ) := do
  let (ys,t) ← IndexedCode.evalCode (TableSlice.pair j k) xs (10*xs.length+3)
  let (x,zs,u) ← ReadSystem.many ReducedInput.fraction n ys
  let (y,[],v) ← ReadSystem.many ReducedInput.fraction n zs | none
  let (q,w) ← WordOrthogonalRatio.run x y
  return (q,t+u+v+w)

theorem projects : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A T : Table d) (j k : Fin d),
    ∃ t, project j k (encode A ++ encode T) = some (ratio (A j) (T k),t) ∧
    t + EncodingSize.rational (ratio (A j) (T k)) ≤ p.eval (size A+size T) := by
  obtain ⟨p,hp⟩ := WordVectorLimit.projection
  let r := (3*X)*ReducedInput.limit.comp (3*X)
  refine ⟨10*(2*memory)+3+r+r+p,?_⟩
  intro d A T j k
  have hq : PolyReader.Reads ReducedInput.fraction rational ReducedInput.limit := by
    intro q ys
    obtain ⟨t,ht,hb⟩ := ReducedInput.polynomial q ys
    exact ⟨t,ht,hb.trans (Nat.le_mul_of_pos_left _ (by rw [rational_length]; omega))⟩
  have hv : PolyReader.Reads (ReadSystem.many ReducedInput.fraction d) (@rationals d)
      ReducedInput.limit := PolyReader.many_spec hq d
  obtain ⟨t,he,ht⟩ := TableSlice.pair_spec A T j k []
  rw [List.append_nil] at he ht
  obtain ⟨u,hu,bu⟩ := hv (A j) (rationals (T k))
  obtain ⟨v,hw,bv⟩ := hv (T k) []
  rw [List.append_nil] at hw
  refine ⟨t+u+v+WordOrthogonalRatio.cost (A j) (T k),?_,?_⟩
  · simp only [project,IndexedCode.exact_run,he,Option.bind_eq_bind,Option.bind_some,
      hu,hw,WordOrthogonalRatio.execution,Option.pure_def,ratio]
  · have bound (V : Table d) (i : Fin d) (h : size V ≤ size A+size T) :
        (rationals (V i)).length * ReducedInput.limit.eval (rationals (V i)).length ≤
          r.eval (size A+size T) := by
      have hl : (rationals (V i)).length ≤ 3*(size A+size T) := by
        rw [rationals_length]
        have := TableUniform.dimension V
        have := entry V i
        omega
      simp only [r,eval_mul,eval_comp,eval_X,eval_ofNat]
      exact Nat.mul_le_mul hl (evalMono _ hl)
    rw [Nat.add_assoc (t+u+v),eval_add,eval_add,eval_add,eval_add,eval_mul,eval_ofNat,eval_ofNat]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (pair_length A T)) _))
      (bu.trans (bound A j (Nat.le_add_right _ _))))
      (bv.trans (bound T k (Nat.le_add_left _ _))))
      ((hp _ _).trans (evalMono p (Nat.add_le_add (entry A j) (entry T k))))

def coefficient (B : RationalBasis n) (U : Change n) (j k : Fin n) (cap : ℕ) := do
  let (xs,t) ← prepare B U cap
  let (q,u) ← project j k xs
  return (q,t+u)

theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (B : RationalBasis d) (U : Change d)
    (j k : Fin d) (cap : ℕ), ∃ t, coefficient B U j k cap = some (coeff B U j k,t) ∧
    t+EncodingSize.rational (coeff B U j k) ≤ p.eval (B.encodingSize + RestoreSize.matrixSize U) := by
  obtain ⟨a,ha⟩ := prepared
  obtain ⟨b,hb⟩ := projects
  obtain ⟨p,hp⟩ := sizes
  refine ⟨a+b.comp p,?_⟩
  intro d B U j k cap
  obtain ⟨t,ht,hm⟩ := ha B U cap
  obtain ⟨u,hu,hn⟩ := hb (columns B U) (orth B U) j k
  refine ⟨t+u,?_,?_⟩
  · simp only [coefficient,ht,Option.bind_eq_bind,Option.bind_some,hu,Option.pure_def,RationalOrthogonal.coeff]
  · rw [eval_add,eval_comp,Nat.add_assoc]
    exact Nat.add_le_add hm (hn.trans (evalMono _ (hp B U)))

variable (B : RationalBasis n) (U : Change n) (j k : Fin n) (cap : ℕ)

def cost :=
  ((coefficient B U j k cap).get (by
    obtain ⟨_,h⟩ := certified
    obtain ⟨_,he,_⟩ := h B U j k cap
    rw [he]; rfl)).2

theorem execution :
    coefficient B U j k cap = some (coeff B U j k,cost B U j k cap) := by
  obtain ⟨_,h⟩ := certified
  obtain ⟨_,he,_⟩ := h B U j k cap
  simp only [cost,he]
  rfl

theorem cost_bound : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (V : Change d)
    (i j : Fin d) (m : ℕ), cost A V i j m ≤ p.eval (A.encodingSize+RestoreSize.matrixSize V) := by
  obtain ⟨p,h⟩ := certified
  refine ⟨p,?_⟩
  intro d A V i j m
  obtain ⟨t,ht,hu⟩ := h A V i j m
  rw [execution,Option.some.injEq,Prod.mk.injEq] at ht
  exact ht.2.le.trans ((Nat.le_add_right _ _).trans hu)

end FlatnessBits.TableWire
