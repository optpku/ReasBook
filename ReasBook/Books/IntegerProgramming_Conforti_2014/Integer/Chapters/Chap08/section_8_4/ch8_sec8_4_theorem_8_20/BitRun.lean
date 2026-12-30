/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20

/- A bit-list implementation of the bounded table enumeration in 8.20.
The result is a benchmark, not a proof of the fast bound. The machine has
immutable cons cells. One transition is a bounded local case on tags/bits,
reading heads/tails, branching and allocating a bounded number of cells.
A pure return and resuming after a bind each count once. Tail transfers
are fused into the next transition. Counters are instrumentation only. The data
path uses no unit-cost arbitrary-precision numbers or vector indexing. -/

namespace CuttingStockProblem.BitRun
open Binary

structure Work (α : Type) where
  out : α
  steps : ℕ
  deriving Repr

instance : Monad Work where
  pure a := ⟨a,1⟩
  bind x f := let y := f x.out; ⟨y.out,x.steps + y.steps + 1⟩

variable {α β : Type}

@[simp] lemma pure_out (x : α) : (pure x : Work α).out = x := rfl
@[simp] lemma bind_out (x : Work α) (f : α → Work β) :
    (x >>= f).out = (f x.out).out := rfl
@[simp] lemma pure_steps (x : α) : (pure x : Work α).steps = 1 := rfl
@[simp] lemma bind_steps (x : Work α) (f : α → Work β) :
    (x >>= f).steps = x.steps + (f x.out).steps + 1 := rfl

abbrev Word := List Bool
abbrev Vec := List Word
abbrev Row := Word × Vec
abbrev Rows := List Row

def copyOnto (ys : List α) : List α → Work (List α)
  | [] => pure ys
  | x::xs => do
    let t ← copyOnto ys xs
    return x::t

def visit (f : α → Work β) : List α → Work (List β)
  | [] => pure []
  | x::xs => do
    let y ← f x
    let t ← visit f xs
    return y::t

def expand (f : α → Work (List β)) : List α → Work (List β)
  | [] => pure []
  | x::xs => do
    let y ← f x
    let t ← expand f xs
    copyOnto t y

def keep (f : α → Work Bool) : List α → Work (List α)
  | [] => pure []
  | x::xs => do
    let b ← f x
    let t ← keep f xs
    return if b then x::t else t

@[simp] theorem copy_spec (ys xs : List α) :
    (copyOnto ys xs).out = xs ++ ys := by
  induction xs <;> simp_all [copyOnto]

@[simp] theorem copy_steps (ys xs : List α) :
    (copyOnto ys xs).steps = 2 * xs.length + 1 := by
  induction xs <;> simp_all [copyOnto]; omega

@[simp] theorem visit_spec (f : α → Work β) (xs : List α) :
    (visit f xs).out = xs.map fun x => (f x).out := by
  induction xs <;> simp_all [visit]

@[simp] theorem expand_spec (f : α → Work (List β)) (xs : List α) :
    (expand f xs).out = xs.flatMap fun x => (f x).out := by
  induction xs <;> simp_all [expand]

@[simp] theorem keep_spec (f : α → Work Bool) (xs : List α) :
    (keep f xs).out = xs.filter fun x => (f x).out := by
  induction xs <;> simp_all [keep,List.filter_cons]

def inc (c : Bool) : Word → Work Word
  | [] => pure [c]
  | b::bs => do
    let t ← inc (b && c) bs
    return xor b c :: t

def plus : Word → Word → Bool → Work Word
  | [], y, c => inc c y
  | a::xs, y, c => do
    let z := fullAdder a (y.headD false) c
    let t ← plus xs y.tail z.2
    return z.1 :: t

def times (y : Word) : Word → Work Word
  | [] => pure []
  | b::bs => do
    let t ← times y bs
    plus (if b then y else []) (false::t) false

def isZero : Word → Work Bool
  | [] => pure true
  | b::bs => do
    let z ← isZero bs
    return !b && z

/-- Compare little-endian lists, carrying the tie-break decision
for lower bits into the comparison of more significant bits. -/
def leBits : Word → Word → Bool → Work Bool
  | [], y, c => do
    let z ← isZero y
    return c || !z
  | a::xs, y, c =>
    let b := y.headD false
    do
      let h ← leBits xs y.tail (if a == b then c else b)
      return h

def eqBits (x y : Word) : Work Bool := do
  let a ← leBits x y true
  let b ← leBits y x true
  return a && b

lemma decomp (y : Word) :
    value y = (y.headD false).toNat + 2 * value y.tail := by cases y <;> rfl

@[simp] lemma inc_value (c : Bool) (x : Word) :
    value (inc c x).out = value x + c.toNat := by
  induction x generalizing c with
  | nil => simp [inc,value]
  | cons b bs ih =>
    simp only [inc,bind_out,pure_out,value,ih]
    cases b <;> cases c <;> simp <;> omega

@[simp] lemma plus_value (x y : Word) (c : Bool) :
    value (plus x y c).out = value x + value y + c.toNat := by
  induction x generalizing y c with
  | nil => simp [plus,value]
  | cons a xs ih =>
    simp only [plus,bind_out,pure_out,value,ih]
    have := fullAdder_spec a (y.headD false) c
    have := decomp y
    omega

@[simp] lemma times_value (x y : Word) :
    value (times y x).out = value x * value y := by
  induction x with
  | nil => simp [times,value]
  | cons b bs ih => cases b <;> simp [times,value,ih] <;> ring

@[simp] lemma zero_spec (x : Word) : (isZero x).out = true ↔ value x = 0 := by
  induction x with
  | nil => simp [isZero,value]
  | cons b bs ih => cases b <;> simp [isZero,value,ih]

lemma le_spec (x y : Word) (c : Bool) :
    (leBits x y c).out = true ↔ value x < value y ∨ value x = value y ∧ c = true := by
  induction x generalizing y c with
  | nil =>
    have := zero_spec y
    simp [leBits,value]
    cases h : (isZero y).out <;> simp_all; omega
  | cons a xs ih =>
    simp only [leBits,bind_out,pure_out,ih,value]
    have hd := decomp y
    rw [hd]
    cases a <;> cases c <;> cases y.headD false <;> simp <;> omega

@[simp] lemma le_true (x y : Word) : (leBits x y true).out = true ↔ value x ≤ value y := by
  rw [le_spec]; simp; omega

@[simp] lemma eq_spec (x y : Word) : (eqBits x y).out = true ↔ value x = value y := by
  simp [eqBits]; omega


def words : Word → Work Vec
  | [] => pure [[]]
  | _::bs => do
    let t ← words bs
    expand (fun x => pure [false::x,true::x]) t

def interval (bound : Word) : Work Vec := do
  let t ← words bound
  keep (fun x => leBits x bound true) t

lemma pairs (w n : ℕ) :
    ((List.range n).map (word w)).flatMap (fun x => [false::x,true::x]) =
    (List.range (n*2)).map (word (w+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : word (w+1) (n*2) = false :: word w n := by
      change decide (n*2%2=1) :: word w (n*2/2) = _
      simp
    have h1 : word (w+1) (n*2+1) = true :: word w n := by
      change decide ((n*2+1)%2=1) :: word w ((n*2+1)/2) = _
      rw [show (n*2+1)/2 = n by omega,show (n*2+1)%2 = 1 by omega]
      rfl
    rw [Nat.succ_mul,List.range_succ,List.range_succ (n:=n*2+1),List.range_succ (n:=n*2)]
    simp only [List.map_append,List.flatMap_append,ih]
    simp [h0,h1]

lemma words_spec (x : Word) :
    (words x).out = (List.range (2^x.length)).map (word x.length) := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    simp only [words,bind_out,expand_spec,pure_out,ih,pairs,List.length_cons,pow_succ]

lemma interval_spec (n w : ℕ) (hn : n < 2^w) :
    (interval (word w n)).out = (List.range (n+1)).map (word w) := by
  simp only [interval,bind_out,keep_spec,words_spec,word_length]
  suffices ∀ k, n+1 ≤ k → k ≤ 2^w →
      ((List.range k).map (word w)).filter (fun x => (leBits x (word w n) true).out) =
      (List.range (n+1)).map (word w) from this _ hn le_rfl
  intro k hl
  induction k, hl using Nat.le_induction with
  | base =>
    intro _
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have hi' := List.mem_range.mp hi
    rw [le_true,value_word _ _ (by omega),value_word _ _ hn]
    omega
  | succ k h ih =>
    intro hk
    have hh : (leBits (word w k) (word w n) true).out = false := by
      rw [Bool.eq_false_iff,ne_eq,le_true,value_word _ _ hk,value_word _ _ hn]
      omega
    rw [List.range_succ,List.map_append,List.filter_append,ih (by omega)]
    simp [hh]

def grid (xs : Vec) : Vec → Work (List Vec)
  | [] => pure [[]]
  | _::ds => do
    let tail ← grid xs ds
    expand (fun x => visit (fun s => pure (x::s)) tail) xs

def vector {n : ℕ} (w : ℕ) (v : Fin n → ℕ) := List.ofFn fun i => word w (v i)

lemma grid_spec (ds : Vec) (W w : ℕ) :
    (grid ((List.range (W+1)).map (word w)) ds).out =
    (box W ds.length).map (vector w) := by
  induction ds with
  | nil => simp [box,grid,vector]
  | cons d ds ih =>
    simp only [grid,bind_out,ih,expand_spec,visit_spec,pure_out,List.length_cons,box,
      List.map_flatMap,List.flatMap_map,List.map_map]
    simp [Function.comp_def,vector,List.ofFn_succ]

def dotBits : Vec → Vec → Work Word
  | [], _ => pure []
  | x::xs, ys => do
    let u ← times (ys.headD []) x
    let v ← dotBits xs ys.tail
    plus u v false

lemma dot_spec' {n : ℕ} {w : ℕ} (f g : Fin n → ℕ)
    (hf : ∀ i, f i < 2^w) (hg : ∀ i, g i < 2^w) :
    value (dotBits (vector w f) (vector w g)).out =
      (List.ofFn (fun i => f i * g i)).sum := by
  induction n with
  | zero => simp [vector,dotBits,value]
  | succ n ih =>
    unfold vector
    rw [List.ofFn_succ,List.ofFn_succ (f:=fun i => word w (g i)),List.ofFn_succ
      (f:=fun i => f i*g i)]
    simp [dotBits,value_word _ _ (hf 0),value_word _ _ (hg 0)]
    exact ih _ _ (fun i => hf i.succ) (fun i => hg i.succ)

def widest (W : Word) : Vec → Work Word
  | [] => pure W
  | x::xs => do
    let y ← widest W xs
    let b ← leBits x y true
    return if b then y else x

lemma widest_spec (W : Word) (ds : Vec) (w : ℕ)
    (h : W.length = w) (hd : ∀ x ∈ ds, x.length = w) :
    (widest W ds).out.length = w ∧
    value (widest W ds).out = max (value W) ((ds.map value).foldr max 0) := by
  induction ds with
  | nil => simp [widest,h]
  | cons a l ih =>
    obtain ⟨hl,hv⟩ := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    have ha := hd a (List.mem_cons_self ..)
    simp only [widest,bind_out,pure_out,List.map_cons,List.foldr_cons]
    split <;> rename_i hc <;> rw [le_true] at hc <;> constructor <;> first | assumption | omega

lemma word_inv (x : Word) : word x.length (value x) = x := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    change decide ((b.toNat+2*value bs)%2=1) ::
      word bs.length ((b.toNat+2*value bs)/2) = _
    cases b <;> simp [ih,Nat.add_mul_div_left]

def product : Vec → Work Word
  | [] => pure [true]
  | d::ds => do
    let a ← inc true d
    let t ← product ds
    times t a

def trim : Word → Work Word
  | [] => pure []
  | b::bs => do
    let t ← trim bs
    return if b || !t.isEmpty then b::t else []

def doubles : Vec → Work Word
  | [] => pure [true]
  | _::ds => do
    let t ← doubles ds
    copyOnto t t

def shorter : Word → Word → Work Word
  | [], _ | _, [] => pure []
  | a::as, _::bs => do
    let t ← shorter as bs
    return a :: t

def depth (ds : Vec) : Work Word := do
  let t ← product ds
  let u ← trim t
  let v ← doubles ds
  shorter u.tail v

lemma prod_spec (ds : Vec) :
    value (product ds).out = (ds.map (fun d => value d + 1)).prod := by
  induction ds <;> simp_all [product,value]

lemma trim_spec (x : Word) :
    ((trim x).out = [] ↔ value x = 0) ∧
    (value x ≠ 0 → (trim x).out.length = (value x).log2 + 1) := by
  induction x with
  | nil => simp [trim,value]
  | cons b bs ih =>
    by_cases hz : value bs = 0
    · cases b <;> simp [value,trim,ih.1.mpr hz,hz]; decide
    have hn := mt ih.1.mp hz
    have hp : b.toNat + 2*value bs ≠ 0 := by omega
    have hl : (b.toNat + 2*value bs).log2 = (value bs).log2 + 1 := by
      obtain ⟨h1,h2⟩ := (Nat.log2_eq_iff hz).mp rfl
      apply (Nat.log2_eq_iff hp).mpr
      rw [pow_succ _ (_+1),pow_succ]
      rw [pow_succ] at h2
      cases b <;> simp <;> omega
    simp [trim,hn,value,hz,ih.2 hz,hl]

lemma depth_spec (ds : Vec) :
    (depth ds).out.length = min ((ds.map (fun d => value d + 1)).prod).log2 (2^ds.length) := by
  have hs (x y : Word) : (shorter x y).out.length = min x.length y.length := by
    induction x generalizing y <;> cases y <;> simp_all [shorter]
  have hd : (doubles ds).out.length = 2^ds.length := by
    induction ds <;> simp_all [doubles,pow_succ]; omega
  have hz : value (product ds).out ≠ 0 := by
    rw [prod_spec]
    simp
  simp [depth,hs,hd,(trim_spec _).2 hz,prod_spec]

def widths (ws : Vec) (W : Word) : Work (List Vec) := do
  let digits ← interval W
  let patterns ← grid digits ws
  keep (fun s => do
    let t ← dotBits ws s
    leBits t W true) patterns

def alphabet (ws ds : Vec) (W : Word) : Work Rows := do
  let a ← widest W ds
  let counts ← interval a
  let ss ← widths ws W
  expand (fun s => visit (fun c => pure (c,s)) counts.tail) ss

def tables (r : Rows) : Word → Work (List Rows)
  | [] => pure [[]]
  | _::ks => do
    let ts ← tables r ks
    let rows ← expand (fun t => visit (fun e => pure (e::t)) r) ts
    return []::rows

lemma keep_map {f : α → β} {g : β → Work Bool} {h : α → Bool} {xs : List α}
    (he : ∀ x ∈ xs, (g (f x)).out = h x) :
    (keep g (xs.map f)).out = (xs.filter h).map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,keep,bind_out,bind_out,pure_out,he a (List.mem_cons_self ..),
      ih (fun x hx => he x (List.mem_cons_of_mem _ hx)),List.filter_cons]
    split <;> rfl

lemma tables_map (r : List α) (f : α → Row) (ks : Word) :
    (tables (r.map f) ks).out = (plans r ks.length).map (List.map f) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp [tables,plans,ih,List.map_flatMap,List.flatMap_map,Function.comp_def]

variable {m : ℕ} (p : CuttingStockProblem m)
def ws := vector p.fieldBits p.width
def ds := vector p.fieldBits p.demand
def stock := word p.fieldBits p.stockWidth
def row (e : p.Roll × ℕ) : Row := (word p.fieldBits e.2,vector p.fieldBits e.1.val)
def rows (t : p.Table) := t.map (row p)

lemma fieldW : p.stockWidth < 2^p.fieldBits := (le_max_left _ _).trans_lt p.field_fits
lemma fieldD (i : Fin m) : p.demand i < 2^p.fieldBits := (p.demand_le i).trans_lt p.field_fits

lemma depth_eq : (depth (ds p)).out.length = p.rowLimit := by
  simp [depth_spec,ds,vector,List.map_ofFn,Function.comp_def,fieldD,value_word,rowLimit,demandBox]

lemma max_eq : (widest (stock p) (ds p)).out = word p.fieldBits p.largestEntry := by
  have hd : ∀ x ∈ ds p, x.length = p.fieldBits := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact word_length _ _
  obtain ⟨hl,hv⟩ := widest_spec (stock p) _ _ (word_length _ _) hd
  have he : ((ds p).map value).foldr max 0 = Finset.univ.sup p.demand := by
    have aux (s : List ℕ) : s.foldr max 0 = s.toFinset.sup id := by
      induction s with
      | nil => simp
      | cons x xs ih => simp [ih]
    rw [aux]
    have hu : (List.ofFn p.demand).toFinset = Finset.univ.image p.demand := by
      ext x; simp [List.mem_ofFn]
    simp [ds,vector,List.map_ofFn,Function.comp_def,value_word,fieldD,hu,Finset.sup_image]
  rw [he,show value (stock p) = p.stockWidth from value_word _ _ (fieldW p)] at hv
  have hb : Finset.univ.sup p.width ≤ p.stockWidth :=
    Finset.sup_le fun i _ => p.width_le_stockWidth i
  have he' : value (widest (stock p) (ds p)).out = p.largestEntry := by
    rw [hv,largestEntry,← max_assoc,max_eq_left hb]
  exact (word_inv _).symm.trans (by rw [hl,he'])


lemma box_all {n W : ℕ} {s : Fin n → ℕ} (h : s ∈ box W n) :
    ∀ i, s i ≤ W := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [box,List.mem_flatMap] at h
    obtain ⟨a,ha,hs⟩ := h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    intro i
    exact Fin.cases (by simpa using Nat.le_of_lt_succ (List.mem_range.mp ha))
      (fun j => by simpa using ih ht j) i

lemma widths_eq : (widths (ws p) (stock p)).out =
    p.rolls.map (fun e => vector p.fieldBits e.val) := by
  simp only [widths,bind_out,stock,interval_spec _ _ (fieldW p),grid_spec]
  have e : (ws p).length = m := List.length_ofFn
  rw [e]
  unfold rolls catalogue
  simp only [List.map_map, Function.comp_def,List.attach_map_val,checkWidths_spec]
  apply keep_map
  intro x hx
  rw [Bool.eq_iff_iff,bind_out,fits,le_true,decide_eq_true_eq]
  rw [value_word _ _ (fieldW p),show (ws p) = vector p.fieldBits p.width from rfl,
    dot_spec' _ _ (fun i => (p.width_le_stockWidth i).trans_lt (fieldW p))
      (fun i => (box_all hx i).trans_lt (fieldW p))]

lemma tail_range (a w : ℕ) :
    ((List.range (a+1)).map (word w)).tail =
      (List.range a).map (fun i => word w (i+1)) := by
  rw [List.range_succ_eq_map]
  simp [Function.comp_def]

lemma alphabet_eq : (alphabet (ws p) (ds p) (stock p)).out = p.tableRows.map (row p) := by
  simp only [alphabet,bind_out,max_eq,interval_spec _ _ p.field_fits,widths_eq,
    tail_range,expand_spec,visit_spec,pure_out]
  simp [List.flatMap_map,List.map_flatMap,Function.comp_def,tableRows,rowsFrom,row]

def same : Vec → Vec → Work Bool
  | [], [] => pure true
  | [], _::_ | _::_, [] => pure false
  | a::xs, b::ys => do
    let e ← eqBits a b
    let t ← same xs ys
    return e && t

def absent (v : Vec) : Rows → Work Bool
  | [] => pure true
  | (_,x)::xs => do
    let e ← same x v
    let t ← absent v xs
    return !e && t

def distinct : Rows → Work Bool
  | [] => pure true
  | (_,v)::t => do
    let a ← absent v t
    let b ← distinct t
    return a && b

def amount : Rows → Work Word
  | [] => pure []
  | (c,v)::t => do
    let a ← times c (v.headD [])
    let b ← amount t
    plus a b false

def demandOK (r : Rows) : Vec → Work Bool
  | [] => pure true
  | d::ds => do
    let u ← amount r
    let b ← eqBits u d
    let t ← visit (fun e => pure (e.1,e.2.tail)) r
    let h ← demandOK t ds
    return b && h

def accepts (ds : Vec) (r : Rows) : Work Bool := do
  let d ← distinct r
  let e ← demandOK r ds
  return d && e

lemma same_eq (x y : Vec) :
    (same x y).out = true ↔ x.map value = y.map value := by
  induction x generalizing y <;> cases y <;> simp_all [same]

lemma val_pattern (s : p.Roll) :
    (vector p.fieldBits s.val).map value = List.ofFn s.val := by
  simp [vector,List.map_ofFn,Function.comp_def,value_word,
    fun i => (p.roll_le s i).trans_lt p.field_fits]

lemma absent_iff (s : p.Roll) (t : p.Table) :
    (absent (vector p.fieldBits s.val) (rows p t)).out = true ↔ s ∉ t.map Prod.fst := by
  induction t with
  | nil => simp [rows,absent]
  | cons e t ih =>
    change (absent _ (row p e :: rows p t)).out = true ↔ _
    rw [row,absent,bind_out,bind_out,pure_out,Bool.and_eq_true,
      Bool.not_eq_true',Bool.eq_false_iff,ne_eq,same_eq,val_pattern,val_pattern,
      List.ofFn_injective.eq_iff,ih]
    simp [Subtype.val_inj,eq_comm]

lemma distinct_iff (t : p.Table) :
    (distinct (rows p t)).out = true ↔ (t.map Prod.fst).Nodup := by
  induction t with
  | nil => simp [rows,distinct]
  | cons e t ih =>
    change (distinct (row p e :: rows p t)).out = true ↔ _
    rw [row,distinct,bind_out,bind_out,pure_out,Bool.and_eq_true,absent_iff,ih]
    simp

def encodeRows {n : ℕ} (w : ℕ) (c : α → ℕ) (v : α → Fin n → ℕ) (t : List α) :=
  t.map fun e => (word w (c e), vector w (v e))

lemma amount_eq {w n : ℕ} (c : α → ℕ) (v : α → Fin (n+1) → ℕ) (t : List α)
    (hc : ∀ e ∈ t, c e < 2^w) (hv : ∀ e i, v e i < 2^w) :
    value (amount (encodeRows w c v t)).out = (t.map (fun e => v e 0 * c e)).sum := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    change value (amount ((word w (c a),vector w (v a))::encodeRows w c v t)).out = _
    have he : vector w (v a) = word w (v a 0) :: vector w (fun i => v a i.succ) :=
      List.ofFn_succ
    rw [he]
    simp [amount,ih (fun e h => hc e (List.mem_cons_of_mem _ h)),
      value_word _ _ (hc a (List.mem_cons_self ..)),value_word _ _ (hv a 0)]

lemma demand_eq {w n : ℕ} (c : α → ℕ) (v : α → Fin n → ℕ) (t : List α)
    (d : Fin n → ℕ) (hc : ∀ e ∈ t, c e < 2^w) (hv : ∀ e i, v e i < 2^w)
    (hd : ∀ i, d i < 2^w) :
    (demandOK (encodeRows w c v t) (vector w d)).out = true ↔
    ∀ i, (t.map (fun e => v e i * c e)).sum = d i := by
  induction n with
  | zero => simp [vector,demandOK]
  | succ n ih =>
    have he : vector w d = word w (d 0) :: vector w (fun i => d i.succ) := List.ofFn_succ
    have ht : (visit (fun e : Row => pure (e.1,e.2.tail)) (encodeRows w c v t)).out =
        encodeRows w c (fun e i => v e i.succ) t := by
      simp [encodeRows,vector,Function.comp_def,List.ofFn_succ]
    rw [he,demandOK,bind_out,bind_out,bind_out,bind_out,pure_out,Bool.and_eq_true,eq_spec,
      amount_eq c v t hc hv,value_word _ _ (hd 0),ht,
      ih _ _ (fun e i => hv e i.succ) (fun i => hd i.succ),Fin.forall_fin_succ]

def InRange (t : p.Table) := ∀ e ∈ t, 0 < e.2 ∧ e.2 ≤ p.largestEntry

lemma range_of_plan (k : ℕ) {t : p.Table} (ht : t ∈ plans p.tableRows k) :
    InRange p t := by
  induction k generalizing t with
  | zero => simp [plans] at ht; simp [ht,InRange]
  | succ k ih =>
    rw [plans,List.mem_cons] at ht
    rcases ht with rfl|ht
    · simp [InRange]
    obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · obtain ⟨_,_,hh⟩ := List.mem_flatMap.mp he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
      exact ⟨Nat.succ_pos _,List.mem_range.mp hi⟩
    exact ih hu a ha

lemma accepts_eq {t : p.Table} (ht : InRange p t) :
    (accepts (ds p) (rows p t)).out = p.valid t := by
  rw [Bool.eq_iff_iff,accepts,bind_out,bind_out,pure_out,Bool.and_eq_true,distinct_iff,
    valid_iff,table_exact]
  have h := demand_eq Prod.snd (fun e : p.Roll × ℕ => e.1.val) t p.demand
    (fun e h => (ht e h).2.trans_lt p.field_fits)
    (fun e i => (p.roll_le e.1 i).trans_lt p.field_fits) (fieldD p)
  change (t.map Prod.fst).Nodup ∧ (demandOK (encodeRows _ _ _ t) (vector _ _)).out = true ↔ _
  rw [h]
  exact ⟨fun h => ⟨⟨h.1,ht⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

def total : Rows → Work Word
  | [] => pure []
  | (c,_)::t => do
    let z ← total t
    plus c z false

def choose : List Rows → Work (Option Rows)
  | [] => pure none
  | a::ts => do
    let best ← choose ts
    match best with
    | none => pure (some a)
    | some b => do
      let x ← total a
      let y ← total b
      let h ← leBits x y true
      return some (if h then a else b)

def fields (suffix : Word) : Vec → Work Word
  | [] => pure suffix
  | x::xs => do
    let t ← fields suffix xs
    copyOnto t x

def write : Rows → Work Word
  | [] => pure []
  | (c,v)::t => do
    let s ← write t
    fields s (c::v)

def search (widths demands : Vec) (W : Word) : Work Word := do
  let r ← alphabet widths demands W
  let k ← depth demands
  let ts ← tables r k
  let vs ← keep (accepts demands) ts
  let best ← choose vs
  write (best.getD [])

lemma total_eq (t : p.Table) (h : InRange p t) :
    value (total (rows p t)).out = p.countRolls t := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    change value (total (row p e :: rows p t)).out = _
    rw [row,total,bind_out,plus_value,value_word _ _ ((h e (List.mem_cons_self ..)).2.trans_lt
      p.field_fits),ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    simp [countRolls]

lemma choose_eq (ts : List p.Table) (ht : ∀ t ∈ ts, InRange p t) :
    (choose (ts.map (rows p))).out = (ts.argmin p.countRolls).map (rows p) := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    have hr : ∀ t ∈ ts, InRange p t := fun t h => ht t (List.mem_cons_of_mem _ h)
    rw [List.map_cons,choose,bind_out,ih hr,List.argmin_cons]
    cases he : ts.argmin p.countRolls with
    | none => rfl
    | some b =>
      have hb := hr b (List.argmin_mem he)
      have ha := ht _ (List.mem_cons_self ..)
      simp only [Option.map_some,bind_out,pure_out]
      by_cases hh : p.countRolls b < p.countRolls a
      · simp [hh,total_eq p a ha,total_eq p b hb,not_le.mpr hh]
      · simp [hh,total_eq p a ha,total_eq p b hb,le_of_not_gt hh]

lemma putWord_cat (w n : ℕ) (s : Stream) :
    (putWord w n s).1 = word w n ++ s.1 := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    change _ :: (putWord w (n/2) s).1 = (_ :: word w (n/2)) ++ s.1
    rw [ih]; rfl

lemma fields_eq {n : ℕ} (w : ℕ) (x : Fin n → ℕ) (s : Stream) :
    (fields s.1 (vector w x)).out = (putFields w n x s).1 := by
  induction n with
  | zero => simp [fields,putFields,vector]
  | succ n ih =>
    have h : vector w x = word w (x 0) :: vector w (Fin.tail x) := List.ofFn_succ
    rw [h,fields,bind_out,copy_spec,ih,putFields,putWord_cat]

lemma write_eq (t : p.Table) :
    (write (rows p t)).out = (p.encode t).1 := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    have h : word p.fieldBits e.2 :: vector p.fieldBits e.1.val =
        vector p.fieldBits (p.rowFields e) := by
      simp [vector,rowFields,List.ofFn_succ]
    change (write (row p e :: rows p t)).out = _
    rw [row,write,bind_out,ih,h,encode,fields_eq,encode,putRows]

lemma tables_eq :
    (tables (alphabet (ws p) (ds p) (stock p)).out (depth (ds p)).out).out =
    (plans p.tableRows p.rowLimit).map (rows p) := by
  rw [alphabet_eq,tables_map,depth_eq]; rfl

lemma filter_eq :
    (keep (accepts (ds p)) ((plans p.tableRows p.rowLimit).map (rows p))).out =
    p.validTables.map (rows p) := by
  rw [validTables,checkTables_eq]
  exact keep_map (fun _ h => accepts_eq p (range_of_plan p _ h))

theorem search_eq : (search (ws p) (ds p) (stock p)).out = p.solveBinary.1 := by
  have ht : ∀ t ∈ p.validTables, InRange p t := by
    intro t h
    exact ((p.valid_iff _).mp ((p.validTables_iff _).mp h).1).1.2
  simp only [search,bind_out,tables_eq,filter_eq,choose_eq p _ ht,solveBinary,tableSearch]
  cases p.validTables.argmin p.countRolls with
  | none => rfl
  | some t => exact write_eq p t

/-- Self-delimiting wire input. A word is (1 digit)* 0, a vector is
(1 word)* 0. Malformed strings are outside the encoding theorem. -/
def frame (suffix : Word) : Word → Word
  | [] => false::suffix
  | b::bs => true::b::frame suffix bs

def pack (suffix : Word) : Vec → Word
  | [] => false::suffix
  | x::xs => true::frame (pack suffix xs) x

def input := frame (pack (pack [] (ds p)) (ws p)) (stock p)

def parseWord : Word → Work (Word × Word)
  | true::b::bs => do
    let z ← parseWord bs
    return (b::z.1,z.2)
  | false::bs => pure ([],bs)
  | _ => pure ([],[])

/- Two states of the vector parser. Every invocation consumes at
least one tag or ends at the empty stream. -/
mutual
def parseVec : Word → Work (Vec × Word)
  | true::bs => do
    let r ← parseItem bs
    return (r.1::r.2.1,r.2.2)
  | false::bs => pure ([],bs)
  | [] => pure ([],[])
def parseItem : Word → Work (Word × Vec × Word)
  | true::b::bs => do
    let r ← parseItem bs
    return (b::r.1,r.2)
  | false::bs => do
    let r ← parseVec bs
    return ([],r)
  | _ => pure ([],[],[])
end

def execute (bits : Word) : Work Word := do
  let a ← parseWord bits
  let b ← parseVec a.2
  let c ← parseVec b.2
  search b.1 c.1 a.1

lemma parseWord_spec (s x : Word) :
    parseWord (frame s x) = ⟨(x,s),2*x.length+1⟩ := by
  induction x with
  | nil => simp [frame,parseWord]; rfl
  | cons b bs ih =>
    rw [frame,parseWord,ih]
    change Work.mk _ (2*bs.length+1+1+1) = _
    simp; omega

lemma parseItem_spec (s x : Word) :
    parseItem (frame s x) =
      ⟨(x,(parseVec s).out),(parseVec s).steps + 2*x.length+2⟩ := by
  induction x with
  | nil => simp [frame,parseItem]; rfl
  | cons b bs ih =>
    rw [frame,parseItem,ih]
    change Work.mk _ ((parseVec s).steps+2*bs.length+2+1+1) = _
    simp; omega

lemma parseVec_spec (s : Word) (v : Vec) :
    parseVec (pack s v) = ⟨(v,s),2*(v.map List.length).sum+4*v.length+1⟩ := by
  induction v with
  | nil => simp [pack,parseVec]; rfl
  | cons x xs ih =>
    rw [pack,parseVec,parseItem_spec,ih]
    change Work.mk _ (2*(xs.map List.length).sum+4*xs.length+1+2*x.length+2+1+1) = _
    simp; omega

theorem execute_eq : (execute (input p)).out = p.solveBinary.1 := by
  simp only [execute,input,bind_out,parseWord_spec,parseVec_spec,search_eq]


/- Transition accounting. The following recurrences are derived from
execution and do not occur in the executable data path. -/

lemma visit_steps (f : α → Work β) (xs : List α) :
    (visit f xs).steps = 1 + 3*xs.length + (xs.map fun x => (f x).steps).sum := by
  induction xs <;> simp_all [visit]; omega

lemma keep_steps (f : α → Work Bool) (xs : List α) :
    (keep f xs).steps = 1 + 3*xs.length + (xs.map fun x => (f x).steps).sum := by
  induction xs <;> simp_all [keep]; omega

lemma expand_steps (f : α → Work (List β)) (xs : List α) (s n : ℕ)
    (h : ∀ a, (f a).steps = s ∧ (f a).out.length = n) :
    (expand f xs).steps = 1 + xs.length * (s+2*n+3) := by
  induction xs with
  | nil => simp [expand]
  | cons a xs ih =>
    simp only [expand,bind_steps,copy_steps,ih,(h a).1,(h a).2,List.length_cons,Nat.succ_mul]
    omega

lemma cartesian_steps {γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) :
    (expand (fun a => visit (fun b => pure (f a b)) ys) xs).steps =
    1 + xs.length * (6*ys.length+4) := by
  rw [expand_steps _ _ (1+4*ys.length) ys.length]
  · ring
  · intro a
    simp [visit_steps,List.map_const',List.sum_replicate]
    omega

def generation (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => generation r n + testCount r n * (6*r+4) + 4

lemma table_steps (r : Rows) (k : Word) :
    (tables r k).steps = generation r.length k.length := by
  induction k with
  | nil => rfl
  | cons b k ih =>
    have h : (tables r k).out.length = testCount r.length k.length := by
      simpa using congrArg List.length (tables_map r id k) |>.trans (by
        simp [plans_length])
    simp only [tables,bind_steps,pure_steps,cartesian_steps,ih,h,generation]
    omega

lemma fields_steps (s : Word) (v : Vec) :
    (fields s v).steps = 1 + 2*v.length + 2*(v.map List.length).sum := by
  induction v <;> simp_all [fields]; omega

lemma write_steps (t : p.Table) :
    (write (rows p t)).steps = 1 + t.length * (2 + 2*(m+1) + 2*((m+1)*p.fieldBits)) := by
  induction t with
  | nil => simp [rows,write]
  | cons e t ih =>
    change (write (row p e :: rows p t)).steps = _
    rw [row,write,bind_steps,fields_steps,ih,List.length_cons,Nat.succ_mul]
    have hx : ((vector p.fieldBits e.1.val).map List.length).sum = m*p.fieldBits := by
      simp [vector,List.map_ofFn,Function.comp_def,word_length]
    rw [List.map_cons,List.sum_cons,hx,word_length]
    simp only [List.length_cons,vector,List.length_ofFn]
    ring

def readCost (m L : ℕ) := 2*L+4*m*L+8*m+6
def writeCost (m L k : ℕ) := 1 + k * (2 + 2*(m+1) + 2*((m+1)*L))
def testWork :=
  ((plans p.tableRows p.rowLimit).map (fun t => (accepts (ds p) (rows p t)).steps)).sum

lemma best_eq :
    ((choose (p.validTables.map (rows p))).out).getD [] = rows p p.tableSearch := by
  rw [choose_eq]
  · unfold tableSearch
    cases p.validTables.argmin p.countRolls <;> rfl
  · intro t h
    exact ((p.valid_iff _).mp ((p.validTables_iff _).mp h).1).1.2

theorem execution_steps :
    (execute (input p)).steps =
      readCost m p.fieldBits +
      (alphabet (ws p) (ds p) (stock p)).steps + (depth (ds p)).steps +
      generation (p.rolls.length*p.largestEntry) p.rowLimit +
      (1 + 3*p.compactRun.2.2 + testWork p) +
      (choose (p.validTables.map (rows p))).steps +
      writeCost m p.fieldBits p.tableSearch.length + 5 := by
  have hv (f : Fin m → ℕ) : ((vector p.fieldBits f).map List.length).sum = m*p.fieldBits := by
    simp [vector,List.map_ofFn,Function.comp_def,word_length]
  have hw : (ws p).length = m := List.length_ofFn
  have hd : (ds p).length = m := List.length_ofFn
  have ht : (stock p).length = p.fieldBits := word_length _ _
  have hr : p.tableRows.length = p.rolls.length * p.largestEntry := by
    simp [tableRows,rowsFrom,List.length_flatMap,List.map_const',List.sum_replicate]
  have hs : (tables (alphabet (ws p) (ds p) (stock p)).out (depth (ds p)).out).steps =
      generation (p.rolls.length*p.largestEntry) p.rowLimit := by
    rw [table_steps,alphabet_eq,List.length_map,depth_eq,hr]
  have hk : (keep (accepts (ds p)) ((plans p.tableRows p.rowLimit).map (rows p))).steps =
      1 + 3*p.compactRun.2.2 + testWork p := by
    rw [keep_steps,List.length_map,plans_length,hr,p.compactRun_spec.2.2,List.map_map]; rfl
  simp only [execute,input,bind_steps,parseWord_spec,parseVec_spec,hw,hd,ht,search,hs,
    tables_eq,hk,filter_eq,best_eq,write_steps,readCost,writeCost]
  unfold ws ds
  rw [hv,hv]
  ring

theorem checks_le_execution : p.compactRun.2.2 ≤ (execute (input p)).steps := by
  rw [execution_steps]
  omega

/-- Applies to the bit-list implementation of this particular search. -/
theorem execution_not_polylog :
    ¬ ∃ C d : ℕ, ∀ b : ℕ, (execute (input (unitProblem b))).steps ≤
      C * (cutting_stock_log_factor (unitProblem b).largestEntry)^d := by
  rintro ⟨C,d,h⟩
  exact compact_table_checks_not_polylog ⟨C,d,fun b => (checks_le_execution _).trans (h b)⟩

lemma inc_size (b : Bool) (x : Word) :
    (inc b x).out.length = x.length+1 ∧ (inc b x).steps = 2*x.length+1 := by
  induction x generalizing b with
  | nil => simp [inc]
  | cons a xs ih =>
    simp [inc,(ih (a && b)).1,(ih (a && b)).2]
    omega

lemma plus_size (x y : Word) (b : Bool) :
    (plus x y b).out.length = max x.length y.length + 1 ∧
    (plus x y b).steps = 2*max x.length y.length + 1 := by
  induction x generalizing y b with
  | nil => simpa [plus] using inc_size b y
  | cons a xs ih =>
    obtain ⟨hl,hs⟩ := ih y.tail (fullAdder a (y.headD false) b).2
    simp only [plus,bind_steps,bind_out,pure_steps,pure_out,hl,hs,List.length_tail,List.length_cons]
    omega

lemma le_steps (x y : Word) (c : Bool) :
    (leBits x y c).steps = 2*max x.length y.length + 3 := by
  have z (w : Word) : (isZero w).steps = 2*w.length + 1 := by
    induction w <;> simp_all [isZero]; omega
  induction x generalizing y c with
  | nil => simp [leBits,z]
  | cons a xs ih =>
    simp [leBits,ih]
    omega

lemma eq_steps (x y : Word) : (eqBits x y).steps = 4*max x.length y.length + 9 := by
  simp [eqBits,le_steps,max_comm]
  omega

lemma times_size (y x : Word) :
    (times y x).out.length ≤ y.length + 2*x.length ∧
    (times y x).steps ≤ 1 + x.length * (2*y.length+4*x.length+2) := by
  induction x with
  | nil => simp [times]
  | cons b xs ih =>
    have hx : (if b then y else ([] : Word)).length ≤ y.length := by split <;> simp
    simp only [times,bind_out,bind_steps,(plus_size _ _ _).1,(plus_size _ _ _).2,List.length_cons]
    constructor
    · omega
    · nlinarith [ih.2,show max (if b then y else ([] : Word)).length
        ((times y xs).out.length+1) ≤ y.length+2*xs.length+1 by omega]

def multBound (L : ℕ) := 1 + L*(6*L+2)
def dotBound (L k : ℕ) := 1 + k*(multBound L + 2*(3*L+k)+3)

lemma mul_le {x y : Word} {L : ℕ} (hx : x.length ≤ L) (hy : y.length ≤ L) :
    (times y x).out.length ≤ 3*L ∧ (times y x).steps ≤ multBound L := by
  obtain ⟨hl,ht⟩ := times_size y x
  exact ⟨by omega,ht.trans (Nat.add_le_add_left (Nat.mul_le_mul hx (by omega)) _)⟩

def Fits (L : ℕ) (v : Vec) := ∀ x ∈ v, x.length ≤ L
def Shape (L m : ℕ) (r : Rows) :=
  ∀ e ∈ r, e.1.length ≤ L ∧ Fits L e.2 ∧ e.2.length ≤ m

lemma dot_le {L : ℕ} {x y : Vec} (hx : Fits L x) (hy : Fits L y) :
    (dotBits x y).out.length ≤ 3*L+x.length ∧ (dotBits x y).steps ≤ dotBound L x.length := by
  induction x generalizing y with
  | nil => simp [dotBits,dotBound]
  | cons a xs ih =>
    have h : (y.headD []).length ≤ L := by
      cases y with
      | nil => simp
      | cons b ys => exact hy b (List.mem_cons_self ..)
    obtain ⟨hl,ht⟩ := mul_le (hx a (List.mem_cons_self ..)) h
    obtain ⟨hl',ht'⟩ := ih (y:=y.tail) (fun b hb => hx b (List.mem_cons_of_mem _ hb))
      (fun b hb => hy b (List.mem_of_mem_tail hb))
    simp only [dotBits,bind_steps,bind_out,(plus_size _ _ _).1,(plus_size _ _ _).2,List.length_cons]
    unfold dotBound at *
    constructor
    · omega
    · nlinarith [show max (times (y.headD []) a).out.length (dotBits xs y.tail).out.length
        ≤ 3*L+xs.length by omega]

lemma amount_le {L n : ℕ} {r : Rows} (hr : Shape L n r) :
    (amount r).out.length ≤ 3*L+r.length ∧ (amount r).steps ≤ dotBound L r.length := by
  induction r with
  | nil => simp [amount,dotBound]
  | cons e t ih =>
    obtain ⟨c,v⟩ := e
    obtain ⟨hc,hv,_⟩ := hr (c,v) (List.mem_cons_self ..)
    have h : (v.headD []).length ≤ L := by
      cases v with
      | nil => simp
      | cons b ys => exact hv b (List.mem_cons_self ..)
    change c.length ≤ L at hc
    obtain ⟨hl,ht⟩ := mul_le h hc
    obtain ⟨hl',ht'⟩ := ih (fun b hb => hr b (List.mem_cons_of_mem _ hb))
    simp only [amount,bind_steps,bind_out,(plus_size _ _ _).1,(plus_size _ _ _).2,List.length_cons]
    unfold dotBound at *
    constructor
    · omega
    · nlinarith [show max (times c (v.headD [])).out.length (amount t).out.length
        ≤ 3*L+t.length by omega]

lemma total_le {L n : ℕ} {r : Rows} (hr : Shape L n r) :
    (total r).out.length ≤ L+r.length ∧ (total r).steps ≤ 1+r.length*(2*(L+r.length)+2) := by
  induction r with
  | nil => simp [total]
  | cons e t ih =>
    obtain ⟨c,v⟩ := e
    have hc : c.length ≤ L := (hr (c,v) (List.mem_cons_self ..)).1
    obtain ⟨hl,ht⟩ := ih (fun b hb => hr b (List.mem_cons_of_mem _ hb))
    simp only [total,bind_steps,bind_out,(plus_size _ _ _).1,(plus_size _ _ _).2,List.length_cons]
    constructor
    · omega
    · nlinarith [show max c.length (total t).out.length ≤ L+t.length by omega]

lemma same_le {L : ℕ} {x y : Vec} (hx : Fits L x) (hy : Fits L y) :
    (same x y).steps ≤ 1+x.length*(4*L+12) := by
  induction x generalizing y with
  | nil => cases y <;> simp [same]
  | cons a xs ih =>
    cases y with
    | nil => simp [same]
    | cons b ys =>
      have ht := ih (y:=ys) (fun z hz => hx z (List.mem_cons_of_mem _ hz))
        (fun z hz => hy z (List.mem_cons_of_mem _ hz))
      have ha := hx a (List.mem_cons_self ..)
      have hb := hy b (List.mem_cons_self ..)
      simp only [same,bind_steps,pure_steps,eq_steps,List.length_cons,Nat.succ_mul xs.length]
      omega

def compareRows (L n : ℕ) := 1+n*(4*L+12)

lemma absent_le {L n : ℕ} {r : Rows} {v : Vec} (hr : Shape L n r) (hv : Fits L v) :
    (absent v r).steps ≤ 1+r.length*(compareRows L n+3) := by
  induction r with
  | nil => simp [absent]
  | cons e t ih =>
    obtain ⟨c,u⟩ := e
    obtain ⟨_,hu,hn⟩ := hr (c,u) (List.mem_cons_self ..)
    have h : (same u v).steps ≤ compareRows L n := (same_le hu hv).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)
    have ht := ih (fun z hz => hr z (List.mem_cons_of_mem _ hz))
    simp only [absent,bind_steps,pure_steps,List.length_cons,Nat.succ_mul]
    omega

lemma distinct_le {L n K : ℕ} {r : Rows} (hr : Shape L n r) (hk : r.length ≤ K) :
    (distinct r).steps ≤ 1+r.length*(4+K*(compareRows L n+3)) := by
  induction r with
  | nil => simp [distinct]
  | cons e t ih =>
    obtain ⟨c,u⟩ := e
    have ht : Shape L n t := fun z hz => hr z (List.mem_cons_of_mem _ hz)
    have hl : t.length ≤ K := by simpa using (Nat.le_of_succ_le hk)
    have ha := (absent_le ht (hr (c,u) (List.mem_cons_self ..)).2.1).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)
    have h := ih ht hl
    dsimp only at ha
    simp only [distinct,bind_steps,pure_steps,List.length_cons,Nat.succ_mul]
    omega

def demandCost (L K : ℕ) := dotBound L K + 4*(3*L+K) + 4*K + 15

lemma demand_le {L n K : ℕ} {r : Rows} {d : Vec} (hr : Shape L n r) (hd : Fits L d)
    (hk : r.length ≤ K) :
    (demandOK r d).steps ≤ 1+d.length*demandCost L K := by
  induction d generalizing r with
  | nil => simp [demandOK]
  | cons b ds ih =>
    let f := fun e : Row => (pure (e.1,e.2.tail) : Work Row)
    have hv : (visit f r).steps = 1+4*r.length := by
      simp [visit_steps,f,List.map_const',List.sum_replicate]; omega
    have hlen : (visit f r).out.length = r.length := by simp
    have hs : Shape L n (visit f r).out := by
      intro e he
      rw [visit_spec] at he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      obtain ⟨h1,h2,h3⟩ := hr a ha
      refine ⟨h1,fun x hx => h2 x (List.mem_of_mem_tail hx),?_⟩
      change a.2.tail.length ≤ n
      rw [List.length_tail]; omega
    have h := ih hs (fun x hx => hd x (List.mem_cons_of_mem _ hx)) (hlen.trans_le hk)
    have hb := hd b (List.mem_cons_self ..)
    obtain ⟨hl,ha⟩ := amount_le hr
    have hc : dotBound L r.length ≤ dotBound L K :=
      Nat.add_le_add_left (Nat.mul_le_mul hk (by omega)) _
    simp only [demandOK,bind_steps,pure_steps,List.length_cons,eq_steps,Nat.succ_mul]
    unfold f at h hv
    unfold demandCost at *
    omega

def testBound (L m K : ℕ) :=
  1+K*(4+K*(compareRows L m+3)) + (1+m*demandCost L K) + 3

lemma shape_rows (t : p.Table) : Shape p.fieldBits m (rows p t) := by
  intro e he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  refine ⟨(word_length _ _).le,?_,List.length_ofFn.le⟩
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact (word_length _ _).le

lemma vector_fits {n : ℕ} (L : ℕ) (v : Fin n → ℕ) : Fits L (vector L v) := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact (word_length _ _).le

lemma test_le {t : p.Table} (ht : t.length ≤ p.rowLimit) :
    (accepts (ds p) (rows p t)).steps ≤ testBound p.fieldBits m p.rowLimit := by
  have hk : (rows p t).length ≤ p.rowLimit := by simpa [rows] using ht
  have h := (distinct_le (shape_rows p t) hk).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
  have hd := demand_le (shape_rows p t) (vector_fits _ p.demand) hk
  rw [show (vector p.fieldBits p.demand).length = m from List.length_ofFn] at hd
  simp only [accepts,bind_steps,pure_steps,testBound,ds]
  omega

def pickCost (L K : ℕ) := 2*(1+K*(2*(L+K)+2)) + 2*(L+K)+8

lemma choose_le {L n K : ℕ} {ts : List Rows} (ht : ∀ r ∈ ts, Shape L n r ∧ r.length ≤ K) :
    (choose ts).steps ≤ 1+ts.length*pickCost L K ∧
      ∀ r ∈ (choose ts).out, Shape L n r ∧ r.length ≤ K := by
  induction ts with
  | nil => simp [choose]
  | cons a ts ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun t h => ht t (List.mem_cons_of_mem _ h))
    have ha := ht a (List.mem_cons_self ..)
    have hb (r : Rows) (h : Shape L n r ∧ r.length ≤ K) :
        (total r).out.length ≤ L+K ∧ (total r).steps ≤ 1+K*(2*(L+K)+2) :=
      ⟨(total_le h.1).1.trans (Nat.add_le_add_left h.2 _),
        (total_le h.1).2.trans (Nat.add_le_add_left (Nat.mul_le_mul h.2
          (by have := h.2; omega)) _)⟩
    rw [choose,bind_steps,bind_out,List.length_cons,Nat.succ_mul]
    cases he : (choose ts).out with
    | none =>
      simp only [pure_out,pure_steps,Option.mem_def,Option.some.injEq]
      exact ⟨by unfold pickCost at *; omega,fun _ h => h ▸ ha⟩
    | some b =>
      have hh := h₂ b he
      obtain ⟨hl,hs⟩ := hb a ha
      obtain ⟨hl',hs'⟩ := hb b hh
      simp only [bind_steps,bind_out,pure_steps,pure_out,le_steps,Option.mem_def,Option.some.injEq]
      constructor
      · unfold pickCost at *; omega
      · intro r h
        subst r
        split <;> assumption

def gridCost (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => gridCost r k + 2 + r*(6*r^k+4)

lemma grid_steps (xs ys : Vec) :
    (grid xs ys).out.length = xs.length ^ ys.length ∧
    (grid xs ys).steps = gridCost xs.length ys.length := by
  induction ys with
  | nil => simp [grid,gridCost]
  | cons y ys ih =>
    simp only [grid,bind_out,bind_steps,cartesian_steps,ih.1,ih.2,List.length_cons,gridCost]
    constructor
    · simp [List.length_flatMap,List.map_const',List.sum_replicate,ih.1,pow_succ,
        Nat.mul_comm]
    · omega

lemma words_steps (x : Word) :
    (words x).steps + 7 = 8*2^x.length+2*x.length := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    rw [words,bind_steps,expand_steps _ _ 1 2 (fun _ => ⟨rfl,rfl⟩),
      words_spec,List.length_map,List.length_range,List.length_cons,pow_succ]
    omega

def intervalCost (L : ℕ) := 8*2^L + 2*L + 2 + 2^L*(2*L+6)

lemma sum_le {f : α → ℕ} {xs : List α} {B : ℕ} (hf : ∀ x ∈ xs, f x ≤ B) :
    (xs.map f).sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih fun b hb => hf b (List.mem_cons_of_mem _ hb)) (hf _ (List.mem_cons_self ..))

lemma interval_le (x : Word) : (interval x).steps ≤ intervalCost x.length := by
  have h : ((words x).out.map fun v => (leBits v x true).steps).sum ≤
      (words x).out.length*(2*x.length+3) := by
    apply sum_le
    intro v hv
    rw [words_spec] at hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    rw [le_steps,word_length,max_self]
  have hl : (words x).out.length = 2^x.length := by simp [words_spec]
  rw [interval,bind_steps,keep_steps,hl]
  rw [hl] at h
  unfold intervalCost
  nlinarith [words_steps x]

def widthBound (L m W : ℕ) := intervalCost L + gridCost (W+1) m +
  1 + (W+1)^m * (dotBound L m + 2*(3*L+m)+10) + 2

lemma width_le :
    (widths (ws p) (stock p)).steps ≤ widthBound p.fieldBits m p.stockWidth := by
  let g := grid (interval (stock p)).out (ws p)
  let f := fun s => do
    let t ← dotBits (ws p) s
    leBits t (stock p) true
  have hl : (stock p).length = p.fieldBits := word_length _ _
  have hw : (ws p).length = m := List.length_ofFn
  have hs : (interval (stock p)).out.length = p.stockWidth+1 := by
    simp [stock,interval_spec _ _ (fieldW p)]
  have hg : g.out.length = (p.stockWidth+1)^m ∧ g.steps = gridCost (p.stockWidth+1) m :=
    by simpa only [hs,hw] using grid_steps (interval (stock p)).out (ws p)
  have hh : (g.out.map fun v => (f v).steps).sum ≤
      g.out.length*(dotBound p.fieldBits m + 2*(3*p.fieldBits+m)+7) := by
    apply sum_le
    intro v hv
    have hv' : Fits p.fieldBits v := by
      unfold g stock at hv
      rw [interval_spec _ _ (fieldW p),grid_spec] at hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      exact vector_fits _ _
    have hw' : Fits p.fieldBits (ws p) := vector_fits _ _
    obtain ⟨hx,hy⟩ := dot_le hw' hv'
    rw [hw] at hx hy
    simp only [f,bind_steps,le_steps,hl]
    omega
  have hi := interval_le (stock p)
  rw [hl] at hi
  change (interval (stock p)).steps + (g.steps+(keep f g.out).steps+1)+1 ≤ _
  rw [keep_steps,hg.1,hg.2]
  rw [hg.1] at hh
  unfold widthBound
  nlinarith

lemma widest_cost (W : Word) (d : Vec) (hd : ∀ x ∈ d, x.length = W.length) :
    (widest W d).steps = 1+d.length*(2*W.length+6) := by
  induction d with
  | nil => simp [widest]
  | cons x xs ih =>
    have h := fun a ha => hd a (List.mem_cons_of_mem x ha)
    have hl := (widest_spec W xs _ rfl h).1
    rw [widest,bind_steps,ih h,bind_steps,pure_steps,le_steps,hl,hd x (List.mem_cons_self ..),
      max_self,List.length_cons,Nat.succ_mul xs.length]
    omega

def alphabetBound (L m W a : ℕ) :=
  1+m*(2*L+6)+intervalCost L + widthBound L m W + 1+(W+1)^m*(6*a+4)+3

lemma rolls_bound : p.rolls.length ≤ (p.stockWidth+1)^m := by
  unfold rolls catalogue
  simp only [List.length_map,List.length_attach,checkWidths_spec]
  exact (List.length_filter_le _ _).trans_eq (box_length _ _)

lemma alphabet_le :
    (alphabet (ws p) (ds p) (stock p)).steps ≤
      alphabetBound p.fieldBits m p.stockWidth p.largestEntry := by
  have hw : (stock p).length = p.fieldBits := word_length _ _
  have hd : ∀ x ∈ ds p, x.length = (stock p).length := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (word_length _ _).trans hw.symm
  have hi := interval_le (word p.fieldBits p.largestEntry)
  rw [word_length] at hi
  simp only [alphabet,bind_steps,cartesian_steps,widest_cost _ _ hd,hw,
    show (ds p).length = m from List.length_ofFn,max_eq,interval_spec _ _ p.field_fits,
    List.length_tail,List.length_map,List.length_range,Nat.add_sub_cancel,widths_eq,alphabetBound]
  have hb := Nat.mul_le_mul_right (6*p.largestEntry+4) (rolls_bound p)
  have := width_le p
  omega

def productUnit (L n : ℕ) := 2*L+4 + (1+(L+1)*(2*(1+n*(2*(L+1)))+4*(L+1)+2))

lemma product_le {d : Vec} {L n : ℕ} (hd : Fits L d) (hn : d.length ≤ n) :
    (product d).out.length ≤ 1+d.length*(2*(L+1)) ∧
    (product d).steps ≤ 1+d.length*productUnit L n := by
  induction d with
  | nil => simp [product]
  | cons a xs ih =>
    have ha := hd a (List.mem_cons_self ..)
    have hk := Nat.le_of_succ_le hn
    obtain ⟨hl,hs⟩ := ih (fun b h => hd b (List.mem_cons_of_mem _ h)) hk
    obtain ⟨hx,ht⟩ := times_size (product xs).out (inc true a).out
    obtain ⟨hi,hc⟩ := inc_size true a
    have hl' := hl.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
    have hm := ht.trans (Nat.add_le_add_left (Nat.mul_le_mul
      (show (inc true a).out.length ≤ L+1 by omega)
      (show 2*(product xs).out.length+4*(inc true a).out.length+2 ≤
        2*(1+n*(2*(L+1)))+4*(L+1)+2 by omega)) _)
    simp only [product,bind_out,bind_steps,List.length_cons,Nat.succ_mul xs.length]
    unfold productUnit at *
    omega

lemma trim_steps (x : Word) : (trim x).steps = 2*x.length+1 := by
  induction x <;> simp_all [trim]; omega

lemma doubles_steps (d : Vec) :
    (doubles d).out.length = 2^d.length ∧
    (doubles d).steps ≤ 2*2^d.length + 2*d.length := by
  induction d with
  | nil => simp [doubles]
  | cons x xs ih =>
    simp only [doubles,bind_out,bind_steps,copy_spec,copy_steps,List.length_append,
      ih.1,List.length_cons,pow_succ]
    omega

lemma shorter_le (x y : Word) : (shorter x y).steps ≤ 2*y.length+1 := by
  induction x generalizing y with
  | nil => simp [shorter]
  | cons a xs ih =>
    cases y with
    | nil => simp [shorter]
    | cons b ys => simp [shorter]; have := ih ys; omega

def depthBound (L m : ℕ) :=
  1+m*productUnit L m + 2*(1+m*(2*(L+1))) + 4*2^m + 2*m + 5

lemma depth_le : (depth (ds p)).steps ≤ depthBound p.fieldBits m := by
  have hl : (ds p).length = m := List.length_ofFn
  have h : Fits p.fieldBits (ds p) := vector_fits _ _
  obtain ⟨hx,hs⟩ := product_le h hl.le
  obtain ⟨hy,ht⟩ := doubles_steps (ds p)
  have hh := shorter_le (trim (product (ds p)).out).out.tail (doubles (ds p)).out
  rw [hy] at hh
  rw [hl] at hx hs ht hh
  simp only [depth,bind_steps,trim_steps,depthBound]
  omega

lemma plan_length {r : List α} {k : ℕ} {t : List α} (ht : t ∈ plans r k) :
    t.length ≤ k := by
  induction k generalizing t with
  | zero => simp [plans] at ht; simp [ht]
  | succ k ih =>
    rw [plans,List.mem_cons] at ht
    rcases ht with rfl|ht
    · simp
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp ht
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact Nat.succ_le_succ (ih hu)

lemma gen_mono {r s : ℕ} (k : ℕ) (h : r ≤ s) :
    testCount r k ≤ testCount s k ∧ generation r k ≤ generation s k := by
  induction k with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ k ih =>
    simp only [testCount,generation]
    exact ⟨Nat.add_le_add_right (Nat.mul_le_mul ih.1 h) _,
      Nat.add_le_add_right (Nat.add_le_add ih.2 (Nat.mul_le_mul ih.1 (by omega))) _⟩

/-- Only input parameters occur in this upper bound. K is computed from
the demands by the 8.19 and parity estimates, not a supplied witness. -/
def budget (L m W a K : ℕ) :=
  let R := (W+1)^m*a
  let N := testCount R K
  readCost m L + alphabetBound L m W a + depthBound L m + generation R K +
    (1+3*N+N*testBound L m K) + (1+N*pickCost L K) + writeCost m L K + 5

theorem execution_upper :
    (execute (input p)).steps ≤
      budget p.fieldBits m p.stockWidth p.largestEntry p.rowLimit := by
  let N := testCount ((p.stockWidth+1)^m*p.largestEntry) p.rowLimit
  obtain ⟨hc,hg⟩ := gen_mono p.rowLimit (Nat.mul_le_mul_right p.largestEntry (rolls_bound p))
  have hr : p.tableRows.length = p.rolls.length * p.largestEntry := by
    simp [tableRows,rowsFrom,List.length_flatMap,List.map_const',List.sum_replicate]
  have hn : (plans p.tableRows p.rowLimit).length ≤ N := by rw [plans_length,hr]; exact hc
  have ht : testWork p ≤ N*testBound p.fieldBits m p.rowLimit :=
    (sum_le (fun _ h => test_le p (plan_length h))).trans (Nat.mul_le_mul_right _ hn)
  have hv : (p.validTables.map (rows p)).length ≤ N := by
    rw [List.length_map,validTables,checkTables_eq]
    exact (List.length_filter_le _ _).trans hn
  have hs : ∀ r ∈ p.validTables.map (rows p), Shape p.fieldBits m r ∧ r.length ≤ p.rowLimit := by
    intro r hr
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp hr
    exact ⟨shape_rows p t, by simpa [rows] using ((p.validTables_iff _).mp h).2⟩
  have hp := (choose_le hs).1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hv) _)
  have hw : writeCost m p.fieldBits p.tableSearch.length ≤ writeCost m p.fieldBits p.rowLimit :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ p.tableSearch_spec.2.2.1) _
  have ha := alphabet_le p
  have hd := depth_le p
  rw [execution_steps,p.compactRun_spec.2.2]
  unfold N at ht hp
  dsimp only [budget]
  omega

lemma frame_length (s x : Word) : (frame s x).length = s.length+2*x.length+1 := by
  induction x <;> simp_all [frame]; omega

lemma pack_length (s : Word) (x : Vec) :
    (pack s x).length = s.length+2*(x.map List.length).sum+2*x.length+1 := by
  induction x <;> simp_all [pack,frame_length]; omega

theorem input_length :
    (input p).length = (2*m+1)*(2*p.fieldBits)+4*m+3 := by
  have hv (f : Fin m → ℕ) : ((vector p.fieldBits f).map List.length).sum = m*p.fieldBits := by
    simp [vector,List.map_ofFn,Function.comp_def,word_length]
  rw [input,frame_length,pack_length,pack_length,ws,ds,stock,hv,hv,word_length]
  simp only [vector,List.length_nil,List.length_ofFn]
  ring

/-- Correctness, step accounting and the finite upper bound concern
the very same bit-list computation. -/
theorem execute_spec :
    ∃ t : p.Table, p.decode (execute (input p)).out = some t ∧
      (p.tableUsage t).IsOptimal p.demand ∧ ExactDemand p.demand (p.tableUsage t) ∧
      t.length ≤ p.rowLimit ∧ (t.map Prod.fst).Nodup ∧
      (execute (input p)).out.length = t.length*((m+1)*p.fieldBits) ∧
      p.compactRun.2.2 ≤ (execute (input p)).steps ∧
      (execute (input p)).steps ≤ budget p.fieldBits m p.stockWidth p.largestEntry p.rowLimit := by
  obtain ⟨ho,he,hk,hd,hc⟩ := p.tableSearch_spec
  rw [execute_eq]
  refine ⟨p.tableSearch,p.decode_encode _ hk (fun e h => (hc e h).2),ho,he,hk,hd,
    (p.encode_size _).1,checks_le_execution p,execution_upper p⟩

/-- The product bound on p. 343 fails for this implementation even
with a single item type. -/
theorem execution_not_product :
    ¬ HasLogEntryExponentialRunningTime (fun p : CuttingStockProblem 1 =>
      (execute (input p)).steps) := by
  rintro ⟨C,c,h⟩
  apply execution_not_polylog
  refine ⟨C * 2^c,1,fun b => ?_⟩
  simpa [Nat.mul_comm] using h (unitProblem b)

/-- Even an exponent on the logarithm would not suffice for this
enumeration. The printed theorem itself uses a product. -/
theorem execution_not_nested :
    ¬ ∃ C c : ℕ, ∀ n : ℕ, ∀ q : CuttingStockProblem n,
      (execute (input q)).steps ≤ C * (cutting_stock_log_factor q.largestEntry)^(2^(c*n)) := by
  rintro ⟨C,c,h⟩
  exact execution_not_polylog ⟨C,2^c,fun b => by simpa using h 1 (unitProblem b)⟩

/-- Quantifiers for the product bound. A single pair of constants
must work across dimensions. The discrete factor also covers a=0,1. -/
def UniformProduct (cost : ∀ n : ℕ, CuttingStockProblem n → ℕ) : Prop :=
  ∃ C c : ℕ, ∀ n : ℕ, ∀ q : CuttingStockProblem n,
    cost n q ≤ cutting_stock_log_factor q.largestEntry * (C * 2^(c*n))

theorem execution_not_uniform :
    ¬ UniformProduct (fun _ q => (execute (input q)).steps) := by
  rintro ⟨C,c,h⟩
  exact execution_not_product ⟨C,c,h 1⟩

/-- The two boundary stages in execution_steps. Includes the three
continuations from input parsing into the search. -/
def ioSteps := readCost m p.fieldBits + (write (rows p p.tableSearch)).steps

lemma io_exact :
    ioSteps p = readCost m p.fieldBits + writeCost m p.fieldBits p.tableSearch.length := by
  rw [ioSteps,write_steps]; rfl

theorem io_bound :
    ioSteps p ≤ p.fieldBits * (19 * 2^(2*m)) := by
  have hl : 1 ≤ p.fieldBits := Nat.succ_pos _
  have hm : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have hk := p.tableSearch_spec.2.2.1.trans p.rowLimit_parity
  have h1 : 1 ≤ 2^m := Nat.two_pow_pos _
  have hr : readCost m p.fieldBits ≤ 12*(m+1)*p.fieldBits := by
    unfold readCost
    nlinarith [Nat.mul_le_mul_left m hl]
  have hw : 2+2*(m+1)+2*((m+1)*p.fieldBits) ≤ 6*((m+1)*p.fieldBits) := by
    nlinarith [Nat.mul_le_mul_left m hl]
  have hp : 1 ≤ 2^m * 2^m * p.fieldBits := Nat.mul_pos (Nat.mul_pos h1 h1) hl
  rw [io_exact,two_mul,pow_add]
  calc
    _ ≤ 12*(2^m*2^m)*p.fieldBits + (1 + 2^m*(6*(2^m*p.fieldBits))) := by
      refine Nat.add_le_add (hr.trans ?_) (Nat.add_le_add_left
        (Nat.mul_le_mul hk (hw.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm)))) _)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (hm.trans (Nat.le_mul_of_pos_right _ h1)))
    _ ≤ _ := by nlinarith

theorem io_uniform : UniformProduct (fun _ q => ioSteps q) := by
  refine ⟨19,2,fun n q => (io_bound q).trans (Nat.mul_le_mul_right _ ?_)⟩
  unfold fieldBits cutting_stock_log_factor
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.succ_le_succ (Nat.log_mono_right (Nat.le_succ _))
end CuttingStockProblem.BitRun
