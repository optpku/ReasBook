/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnWire
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OperandRead

namespace FlatnessBits.RawReader
open Stream SwapField TriplePad Binary FractionExpr Polynomial

def width (a b : ℤ) := EncodingSize.integer a + EncodingSize.integer b
def pad := single ⊙ₛ skip

theorem pad_one (a : ℤ) :
    Pass pad (integer a) [] [] (zeros (a.natAbs.size+2)) (3*a.natAbs.size+4) := by
  have h := unit_zero.seq (skipped a)
  rw [show a.natAbs.size+2 = 1+(a.natAbs.size+1) by omega,
      show 3*a.natAbs.size+4 = 1+(2+(3*a.natAbs.size+1)) by omega]
  simpa only [pad,zeros,List.replicate_add,List.replicate_one,List.nil_append] using h

def top := echo ⊙ₛ pad
def bottom := save ⊙ₛ echo ⊙ₛ SwapField.restore ⊙ₛ pad
def pair (a b : ℤ) := integer a ++ integer b
def topCost (a b : ℤ) := 1+(2*(integer a).length+(3*b.natAbs.size+4))
def bottomCost (a b : ℤ) := 1+(2*(integer a).length+(2*(integer b).length+
  (3*a.natAbs.size+4+(2*(integer a).length+1))))

theorem top_run (a b : ℤ) (tail : Bits) :
    run (program top) (pair a b ++ tail) (topCost a b) =
      some (WordReader.input (width a b) a,topCost a b) := by
  have h := complete ((echoed a []).seq (pad_one b)) tail
  rw [WordReader.input,show width a b - a.natAbs.size =
    b.natAbs.size+2 by simp only [width,EncodingSize.integer_eq]; omega]
  simpa only [top,topCost,pair,zeros,List.nil_append] using h

theorem bottom_run (a b : ℤ) (tail : Bits) :
    run (program bottom) (pair a b ++ tail) (bottomCost a b) =
      some (WordReader.input (width a b) b,bottomCost a b) := by
  have k := pad_one a
  rw [← List.append_nil (integer a)] at k
  have h := complete ((saved a).seq ((echoed b _).seq (OperandPad.takeBack k))) tail
  rw [WordReader.input,show width a b - b.natAbs.size =
    a.natAbs.size+2 by simp only [width,EncodingSize.integer_eq]; omega]
  simpa only [bottom,bottomCost,pair,zeros,List.nil_append,List.append_nil] using h

def cursor (xs : Bits) : Option (Bits × ℕ) :=
  (ReadDigits.trace ReadDigits.code (2*xs.length) ⟨0,xs,[],[]⟩).map Prod.snd

theorem cursor_spec (a : ℤ) (tail : Bits) :
    cursor (integer a ++ tail) = some (tail,3*a.natAbs.size+4) := by
  have h := ReadDigits.int_spec a tail
  unfold ReadDigits.int at h
  unfold cursor
  cases e : ReadDigits.trace _ _ _ with
  | none => rw [e] at h; contradiction
  | some v =>
    rcases v with ⟨ds,ys,t⟩
    rw [e] at h
    cases ds <;> simp at h
    simp [h.2.1,h.2.2]

def read : ReadSystem.Parser WordReduce.Fields := fun xs ↦ do
  let (x,t) ← OperandRead.load top xs
  let (y,u) ← OperandRead.load bottom xs
  let (tail,v) ← cursor xs
  let (rest,r) ← cursor tail
  let (z,s) ← WordReduce.run x y
  return (z,rest,t+u+v+r+s)

def fields (a b : ℤ) := WordReduce.raw (width a b) a b.natAbs

def cost (a b : ℤ) :=
  (topCost a b+FractionOps.loadCost (width a b) a) +
    (bottomCost a b+FractionOps.loadCost (width a b) b) +
    (3*a.natAbs.size+4)+(3*b.natAbs.size+4) + WordReduce.cost (width a b) a b.natAbs

theorem execution (a b : ℤ) (hb : 0 < b) (tail : Bits) :
    read (pair a b ++ tail) = some (fields a b,tail,cost a b) := by
  have ha : EncodingSize.integer a ≤ width a b := Nat.le_add_right _ _
  have hw : b.natAbs.size+1 ≤ width a b := by
    simp only [width,EncodingSize.integer_eq]; omega
  have l := OperandRead.read (top_run a b tail) (by
    simp only [pair,topCost,List.length_append,integer,List.length_cons,natural_length]; omega)
    (by simp only [width,EncodingSize.integer_eq]; omega)
  have r := OperandRead.read (bottom_run a b tail) (by
    simp only [pair,bottomCost,List.length_append,integer,List.length_cons,natural_length]; omega)
    (by omega)
  have g := WordReduce.execution _ _ _ ha hw (by omega)
  rw [Int.natAbs_of_nonneg hb.le] at g
  simp only [read,l,r,Option.bind_eq_bind,Option.bind_some,g]
  simp only [pair,List.append_assoc,cursor_spec,Option.bind_some,fields,cost,Option.pure_def]

theorem canonical (a b : ℤ) (hb : 0 < b) :
    ∃ h : WordReduce.Valid (fields a b), WordReduce.pack _ h = Rat.divInt a b := by
  have ha : EncodingSize.integer a ≤ width a b := Nat.le_add_right _ _
  have hw : b.natAbs.size+1 ≤ width a b := by
    simp only [width,EncodingSize.integer_eq]; omega
  have hv := WordReduce.valid _ _ _ ha hw (by omega)
  refine ⟨hv,?_⟩
  simpa only [Int.natAbs_of_nonneg hb.le] using WordReduce.pack_spec _ _ _ ha hw (by omega) hv

noncomputable def rate : Polynomial ℕ := 32*X+50+WordReduce.limit

theorem cost_bound (a b : ℤ) : cost a b ≤ rate.eval (pair a b).length := by
  have hw : b.natAbs.size+1 ≤ width a b := by
    simp only [width,EncodingSize.integer_eq]; omega
  have hl : width a b ≤ (pair a b).length := by
    simp only [pair,List.length_append,integer,List.length_cons,natural_length,width,
      EncodingSize.integer_eq]; omega
  have h := (WordReduce.bound _ a _ hw).trans (evalMono WordReduce.limit hl)
  simp only [cost,rate,eval_add,eval_mul,eval_ofNat,eval_X,topCost,bottomCost,
    FractionOps.loadCost,pair,List.length_append,integer,List.length_cons,natural_length,
    width,EncodingSize.integer_eq] at h ⊢
  omega

open Conforti96 RationalOrthogonal
open BasisProducts (raw)
open ReadSystem (many)

def fromExpr (e : Expr) := fields (num e) (den e)

theorem packed (e : Expr) :
    ∃ h : WordReduce.Valid (fromExpr e), WordReduce.pack _ h = val e := by
  rw [← value]
  exact canonical _ _ (den_pos e)

variable {n : ℕ} (B : RationalBasis n) (U : Change n)
def grid (d : ℕ) := many (many read d) d
def table := fun j i ↦ fromExpr (WordBasisColumns.entry B U j i)
noncomputable def budget : Polynomial ℕ := X * rate.comp (4*(4+10*X))

theorem decoded (tail : Bits) :
    ∃ t, grid n (ColumnRun.result B U ++ tail) = some (table B U,tail,t) ∧
      t ≤ budget.eval (WordBasisColumns.size B U) := by
  let K := rate.eval (4*(4+10*WordBasisColumns.size B U))
  have h (j i : Fin n) (ys : Bits) : ∃ t,
      read (raw (WordBasisColumns.entry B U j i) ++ ys) =
        some (fromExpr (WordBasisColumns.entry B U j i),ys,t) ∧ t ≤ K :=
    ⟨_,execution _ _ (den_pos _) _, (cost_bound _ _).trans (evalMono _
      ((RawAdd.length _).trans (Nat.mul_le_mul_left 4 (WordBasisColumns.entry_weight B U j i))))⟩
  obtain ⟨t,ht,hu⟩ := ColumnValues.collect (get := many read n)
    (put := ColumnValues.putRow) (v := fun row i ↦ fromExpr (row i))
    (K := n*K) (WordBasisColumns.entry B U)
    (fun j ↦ ColumnValues.collect (v := fromExpr) (put := raw) (get := read) _ (h j)) tail
  refine ⟨t,by rw [ColumnValues.arranged]; exact ht,hu.trans ?_⟩
  rw [← Nat.mul_assoc,budget,eval_mul,eval_X,eval_comp,eval_mul,eval_add,eval_mul,
    eval_ofNat,eval_ofNat,eval_X]
  exact Nat.mul_le_mul_right _ ((MatrixPackets.square U).trans (Nat.le_add_left _ _))

theorem represents (j i : Fin n) :
    ∃ h : WordReduce.Valid (table B U j i), WordReduce.pack _ h = columns B U j i := by
  rw [← WordBasisColumns.value B U j i]
  exact packed _

end FlatnessBits.RawReader

namespace FlatnessBits.ColumnResume
open ColumnFetch Conforti96 RationalOrthogonal Polynomial

/-- Continue from the current configuration with the current instruction
count. The slow fuel bound is evaluated only if the prefix runs out. -/
def step (p : View) (extra : Unit → ℕ) : ℕ → Config → ℕ → Option (Bits × ℕ)
  | 0,s,t => loop p (extra ()) s t
  | fuel+1,s,t =>
    match p.get s.pc with
    | none => none
    | some i =>
      match advance s i with
      | none => some (s.written.reverse,t+1)
      | some u => step p extra fuel u (t+1)

theorem continuation (p : View) (extra : Unit → ℕ) (f : ℕ) (s : Config) (t : ℕ) :
    step p extra f s t = loop p (extra ()+f) s t := by
  induction f generalizing s t with
  | zero => rfl
  | succ f ih =>
    rw [step,Nat.add_succ (extra ()) f,loop]
    cases h : p.get s.pc with
    | none => rfl
    | some i =>
      cases e : advance s i with
      | none => simp [e]
      | some u => simp [e,ih]

def eval (cap n : ℕ) (xs : Bits) :=
  step (programView n) (fun _ ↦ ColumnRun.limit xs.length) cap {left := xs} 0

theorem trace (cap n : ℕ) (xs : Bits) :
    eval cap n xs = run (ColumnRun.program n) xs (ColumnRun.limit xs.length+cap) := by
  rw [eval,continuation]
  exact agrees _ _ _

def decode (cap n : ℕ) (xs : Bits) := do
  let (ys,t) ← eval cap n xs
  let (F,[],u) ← RawReader.grid n ys | none
  return (F,t,u)

variable {n : ℕ} (B : RationalBasis n) (U : Change n)

theorem reads (cap : ℕ) {t : ℕ} (h : ColumnRun.eval n (BasisFields.source B U) =
    some (ColumnRun.result B U,t)) :
    ∃ u, decode cap n (BasisFields.source B U) = some (RawReader.table B U,t,u) ∧
      u ≤ RawReader.budget.eval (WordBasisColumns.size B U) := by
  rw [ColumnRun.eval,IndexedCode.exact_run] at h
  obtain ⟨u,he,hu⟩ := RawReader.decoded B U []
  rw [List.append_nil] at he
  refine ⟨u,?_,hu⟩
  simp only [decode,trace,run_mono h (Nat.le_add_right _ cap),Option.bind_eq_bind,
    Option.bind_some,he]
  rfl

theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (V : Change d)
    (cap : ℕ), ∃ t u, decode cap d (BasisFields.source A V) = some (RawReader.table A V,t,u) ∧
      (ColumnRun.result A V).length < t ∧ t+u ≤ p.eval (A.encodingSize+RestoreSize.matrixSize V) := by
  obtain ⟨p,hp⟩ := ColumnRun.certified
  refine ⟨p+RawReader.budget,?_⟩
  intro d A V cap
  obtain ⟨t,ht,hl,hu⟩ := hp A V
  obtain ⟨u,he,hv⟩ := reads A V cap ht
  refine ⟨t,u,he,hl,?_⟩
  rw [eval_add]
  exact Nat.add_le_add hu hv

/-- An erased proof for the actual returned fields. -/
theorem good (cap : ℕ) :
    (decode cap n (BasisFields.source B U)).isSome = true := by
  obtain ⟨_,h⟩ := certified
  obtain ⟨_,_,he,_⟩ := h B U cap
  rw [he]; rfl

def observed (cap : ℕ) :=
  (decode cap n (BasisFields.source B U)).get (good B U cap)

theorem agrees_table (cap : ℕ) : (observed B U cap).1 = RawReader.table B U := by
  obtain ⟨_,h⟩ := certified
  obtain ⟨_,_,he,_⟩ := h B U cap
  simp only [observed,Option.get_of_eq_some _ he]

theorem valid (cap : ℕ) (j i : Fin n) :
    WordReduce.Valid ((observed B U cap).1 j i) := by
  rw [agrees_table]
  obtain ⟨h,_⟩ := RawReader.represents B U j i
  exact h

def typed (cap : ℕ) : Table n × ℕ × ℕ :=
  let r := observed B U cap
  (fun j i ↦ WordReduce.pack (r.1 j i) (valid B U cap j i),r.2)

theorem carries (cap : ℕ) : (typed B U cap).1 = columns B U := by
  change (fun j i ↦ WordReduce.pack ((observed B U cap).1 j i) (valid B U cap j i)) = _
  funext j i
  obtain ⟨h,he⟩ := RawReader.represents B U j i
  exact (show ∀ f, f = RawReader.table B U j i → ∀ hf,
      WordReduce.pack f hf = columns B U j i from by
        intro f hf
        subst f
        exact fun _ ↦ he) _ (congrFun (congrFun (agrees_table B U cap) j) i) _

theorem bounded : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (V : Change d)
    (cap : ℕ), ∃ t u, typed A V cap = (columns A V,t,u) ∧
      t+u ≤ p.eval (A.encodingSize+RestoreSize.matrixSize V) := by
  obtain ⟨p,h⟩ := certified
  refine ⟨p,?_⟩
  intro d A V cap
  obtain ⟨t,u,he,_,hu⟩ := h A V cap
  refine ⟨t,u,Prod.ext (carries A V cap) ?_,hu⟩
  change (observed A V cap).2 = (t,u)
  simp only [observed,Option.get_of_eq_some _ he]

end FlatnessBits.ColumnResume

namespace FlatnessBits.ColumnResume
open Conforti96 RationalOrthogonal Polynomial ColumnWire
variable {n : ℕ} (B : RationalBasis n) (U : Change n)

/-- The input is the actual writer output. Equality to the specification
is a proof argument and has no runtime cost. -/
def fromTape (cap : ℕ) (xs : Bits) (hx : xs = BasisFields.source B U) : Table n × ℕ × ℕ :=
  let r := (decode cap n xs).get (by rw [hx]; exact good B U cap)
  have hv : ∀ j i, WordReduce.Valid (r.1 j i) := by
    subst xs
    exact valid B U cap
  (fun j i ↦ WordReduce.pack (r.1 j i) (hv j i),r.2)

theorem fromTape_eq (cap : ℕ) (xs : Bits) (hx : xs = BasisFields.source B U) :
    fromTape B U cap xs hx = typed B U cap := by
  subst xs
  rfl

theorem layout : (write B U).1 = BasisFields.source B U := by
  obtain ⟨_,h,_⟩ := written B U
  rw [h]

def compute (cap : ℕ) : Option (Table n × ℕ) :=
  let a := write B U
  let r := fromTape B U cap a.1 (layout B U)
  some (r.1,a.2+r.2.1+r.2.2)

theorem compute_bound : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (V : Change d)
    (cap : ℕ), ∃ t, compute A V cap = some (columns A V,t) ∧
      t ≤ p.eval (A.encodingSize + RestoreSize.matrixSize V) := by
  obtain ⟨p,h⟩ := bounded
  refine ⟨writerCost.comp (3*X)+p,?_⟩
  intro d A V cap
  obtain ⟨v,hv,hw⟩ := written A V
  obtain ⟨t,u,ht,hu⟩ := h A V cap
  refine ⟨v+t+u,?_,?_⟩
  · simp only [compute,fromTape_eq,ht,hv]
  · rw [eval_add,eval_comp,eval_mul,eval_ofNat,eval_X,Nat.add_assoc]
    refine Nat.add_le_add (hw.trans (evalMono _ ?_)) hu
    rw [BasisFields.size]
    have := MatrixPackets.square V
    omega

/-- The second component is the sum of the writer, program and decoder
counts. Its definition makes no use of an a priori polynomial. -/
def cost (cap : ℕ) :=
  ((compute B U cap).get (by
    obtain ⟨_,h⟩ := compute_bound
    obtain ⟨_,he,_⟩ := h B U cap
    rw [he]; rfl)).2

theorem execution (cap : ℕ) :
    compute B U cap = some (columns B U,cost B U cap) := by
  obtain ⟨_,h⟩ := compute_bound
  obtain ⟨_,he,_⟩ := h B U cap
  simp only [cost,he]
  rfl

theorem cost_bound : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (V : Change d)
    (cap : ℕ), cost A V cap ≤ p.eval (A.encodingSize+RestoreSize.matrixSize V) := by
  obtain ⟨p,h⟩ := compute_bound
  refine ⟨p,?_⟩
  intro d A V cap
  obtain ⟨t,ht,hu⟩ := h A V cap
  rw [execution,Option.some.injEq,Prod.mk.injEq] at ht
  exact ht.2.le.trans hu

theorem prefix_independent (f g : ℕ) : eval f n (BasisFields.source B U) =
    eval g n (BasisFields.source B U) := by
  obtain ⟨t,h⟩ := ColumnRun.executed B U
  rw [trace,trace,run_mono h (Nat.le_add_right _ f),run_mono h (Nat.le_add_right _ g)]

theorem cost_independent (f g : ℕ) : cost B U f = cost B U g := by
  have h : decode f n (BasisFields.source B U) = decode g n (BasisFields.source B U) := by
    unfold decode
    rw [prefix_independent B U f g]
  have e : observed B U f = observed B U g := by
    obtain ⟨_,he⟩ := certified
    obtain ⟨_,_,hf,_⟩ := he B U f
    have hg := h.symm.trans hf
    simp only [observed,Option.get_of_eq_some _ hf,Option.get_of_eq_some _ hg]
  have he : compute B U f = compute B U g := by
    simp only [compute,fromTape_eq]
    change some ((typed B U f).1, (write B U).2 + (observed B U f).2.1 +
      (observed B U f).2.2) = some ((typed B U g).1, (write B U).2 +
      (observed B U g).2.1 + (observed B U g).2.2)
    rw [carries,carries,e]
  rw [execution,execution,Option.some.injEq,Prod.mk.injEq] at he
  exact he.2

end FlatnessBits.ColumnResume
