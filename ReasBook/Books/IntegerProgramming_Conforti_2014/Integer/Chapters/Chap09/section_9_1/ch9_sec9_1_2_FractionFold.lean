/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TimedSelect

namespace FlatnessBits.BasisFields
open Stream SwapField MatrixProbe MatrixPackets Conforti96 RestoreSize

def passRat := save ⊙ₛ saveNat

theorem saved_rat (q : ℚ) (r : Bits) :
    Pass passRat (rational q) r ((rational q).reverse ++ r) [] (2*(rational q).length) := by
  simpa only [passRat,rational,List.reverse_append,List.append_assoc,List.nil_append,
    List.length_append,Nat.mul_add] using
    (OperandPad.save_more q.num r).seq (saved_nat q.den _)

theorem passList {α : Type} {f : Block} {v : α → Bits} (xs : List α)
    (h : ∀ a r, Pass f (v a) r ((v a).reverse ++ r) [] (2*(v a).length)) (r : Bits) :
    Pass (repeatB f xs.length) (xs.flatMap v) r ((xs.flatMap v).reverse ++ r) []
      (2*(xs.flatMap v).length) := by
  induction xs generalizing r with
  | nil =>
    intro pre post tail acc out fuel cost p he
    simpa [repeatB,nilB] using he
  | cons a xs ih =>
    simpa only [List.flatMap_cons,List.length_cons,repeatB,List.reverse_append,
      List.append_assoc,List.length_append,List.nil_append,Nat.mul_add] using (h a r).seq (ih _)

variable {n : ℕ}
def atoms {α : Type} (A : Matrix (Fin n) (Fin n) α) :=
  (List.ofFn (fun i ↦ A i)).flatMap List.ofFn

theorem count {α : Type} (A : Matrix (Fin n) (Fin n) α) :
    (atoms A).length = n*n := by
  have h (l : List (Fin n → α)) : (l.flatMap List.ofFn).length = l.length*n := by
    induction l with
    | nil => simp
    | cons r rs ih => simp [ih,add_mul,add_comm]
  rw [atoms,h,List.length_ofFn]

def index (i j : Fin n) := i.val*n+j.val

theorem split_at {α : Type} (A : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    ∃ l r, l.length = index i j ∧ atoms A = l ++ A i j :: r := by
  obtain ⟨rs,rt,hr,he⟩ := at_index (fun s ↦ A s) i
  obtain ⟨cs,ct,hc,hv⟩ := at_index (A i) j
  have h (l : List (Fin n → α)) : (l.flatMap List.ofFn).length = l.length*n := by
    induction l with
    | nil => simp
    | cons r rs ih => simp [ih,add_mul,add_comm]
  refine ⟨rs.flatMap List.ofFn ++ cs,ct ++ rt.flatMap List.ofFn,?_,?_⟩
  · rw [List.length_append,h,hr,hc,index]
  · rw [atoms,he,List.flatMap_append,List.flatMap_cons,hv,List.append_assoc,List.append_assoc,
      List.cons_append]

variable (B : RationalBasis n) (U : Change n)
def source := (atoms U).flatMap integer ++ (atoms B.basisMatrix).flatMap rational

theorem layout : source B U = MatrixWrite.enc U ++
    (List.ofFn (fun i ↦ B.basisMatrix i)).flatMap rationals := by
  simp only [source,atoms,List.flatMap_assoc,MatrixWrite.enc]
  rfl

theorem int_read (i j : Fin n) :
    Bounded (field (index i j)) (source B U) (tags (integer (U i j)))
      (6*(source B U).length+1) := by
  obtain ⟨l,r,hl,hr⟩ := split_at U i j
  apply found
  refine ⟨l,r.flatMap integer ++ (atoms B.basisMatrix).flatMap rational,hl,?_⟩
  rw [source,hr,List.flatMap_append,List.flatMap_cons]
  simp only [List.append_assoc]

def skip (m k : ℕ) := repeatB save m ⊙ₛ repeatB passRat k

theorem skipped (zs : List ℤ) (qs : List ℚ) :
    let w := zs.flatMap integer ++ qs.flatMap rational
    Pass (skip zs.length qs.length) w [] w.reverse [] (2*w.length) := by
  simpa only [skip,List.reverse_append,List.append_nil,List.nil_append,List.length_append,
    Nat.mul_add] using (passList zs OperandPad.save_more []).seq (passList qs saved_rat _)

def num (i j : Fin n) := (skip (n*n) (index i j) ⊙ₛ marked) ⊙ₛ SwapField.restore
def den (i j : Fin n) := ((skip (n*n) (index i j) ⊙ₛ save) ⊙ₛ digits) ⊙ₛ SwapField.restore

theorem extend {f : Block} {p : Bits} (h : Pass f p [] p.reverse [] (2*p.length)) (z : ℤ) :
    Pass (f ⊙ₛ save) (p ++ integer z) [] (p ++ integer z).reverse []
      (2*(p ++ integer z).length) := by
  simpa only [List.nil_append,List.length_append,List.reverse_append,Nat.mul_add] using
    h.seq (OperandPad.save_more z _)

theorem project {f g : Block} {p w : Bits}
    (h : Pass f p [] p.reverse [] (2*p.length))
    (hw : ∀ r, Pass g w r (w.reverse ++ r) (tags w) (4*w.length)) (tail : Bits) :
    Bounded ((f ⊙ₛ g) ⊙ₛ SwapField.restore) ((p ++ w) ++ tail) (tags w)
      (6*((p ++ w) ++ tail).length+1) := by
  have e := h.seq (hw _)
  rw [List.nil_append,← List.reverse_append] at e
  refine ⟨_,keep e tail,?_⟩
  simp only [List.length_append]
  omega

theorem read_pair (i j : Fin n) :
    Bounded (num i j) (source B U) (tags (integer (B.basisMatrix i j).num))
      (6*(source B U).length+1) ∧
    Bounded (den i j) (source B U) (tags (natural (B.basisMatrix i j).den))
      (6*(source B U).length+1) := by
  obtain ⟨l,r,hl,hr⟩ := split_at B.basisMatrix i j
  have h := skipped (atoms U) l
  rw [count,hl] at h
  let q := B.basisMatrix i j
  have hn := project h (MatrixProbe.copy q.num) (natural q.den ++ r.flatMap rational)
  have hd := project (extend h q.num) (MatrixProbe.nat q.den) (r.flatMap rational)
  simpa only [num,den,source,hr,List.flatMap_append,List.flatMap_cons,rational,
    List.append_assoc,q] using And.intro hn hd

theorem size : (source B U).length =
    2*matrixSize U + (2*B.encodingSize+n*n) := by
  rw [layout,List.length_append,MatrixWrite.length,flat_length,RationalBasis.encodingSize_eq_sum]
  have h (i : Fin n) : (rationals (B.basisMatrix i)).length =
      2*(∑ j, EncodingSize.rational (B.basisMatrix i j)) + n := by
    rw [rationals,flat_length]
    simp only [rational_length,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one,Finset.mul_sum]
  simp only [h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,Finset.mul_sum]

end FlatnessBits.BasisFields

namespace FlatnessBits.BasisTerms
open Conforti96 MatrixPackets MatrixProbe Stream Polynomial BasisFields Binary
variable {n : ℕ} (B : RationalBasis n) (U : Change n)

/-- An ordered triple indexes a column of BU, a row, and an inner coordinate. -/
abbrev Place (d : ℕ) := (Fin d × Fin d) × Fin d

def places (d : ℕ) : List (Place d) :=
  (cells d).flatMap fun c ↦ (ids d).map fun k ↦ (c,k)

theorem count (d : ℕ) : (places d).length = d*d*d := by
  have h (l : List (Fin d × Fin d)) :
      (l.flatMap fun c ↦ (ids d).map fun k ↦ (c,k)).length = l.length*d := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_cons,Nat.succ_mul]
      simp [ids,add_comm]
  rw [places,h,MatrixPackets.count]

def rat (c : Place n) := B.basisMatrix c.1.2 c.2
def int (c : Place n) := U c.2 c.1.1

def fragment (q : ℚ) (z : ℤ) :=
  frame (true :: OperandPad.input 0 z q.num) ++ frame (false :: integer q.den)

def text (bs : Bits) := blocks emitBit bs

theorem constant (bs xs : Bits) : Bounded (text bs) xs bs bs.length := by
  induction bs with
  | nil =>
    refine ⟨0,?_,le_rfl⟩
    intro pre post acc out fuel cost p he
    simpa [p,text,blocks,nilB] using he
  | cons a bs ih =>
    rw [List.length_cons,Nat.add_comm]
    exact (stamp a xs).seq ih

def unit (c : Place n) :=
  text [true,true,true,false,true,false] ⊙ₛ field (BasisFields.index c.2 c.1.1) ⊙ₛ
  BasisFields.num c.1.2 c.2 ⊙ₛ text [false,true,false,true,false] ⊙ₛ
  BasisFields.den c.1.2 c.2 ⊙ₛ emitBit false

theorem fragment_eq (q : ℚ) (z : ℤ) :
    fragment q z = [true,true,true,false,true,false] ++
      (tags (integer z) ++ (tags (integer q.num) ++
      ([false,true,false,true,false] ++ (tags (natural q.den) ++ [false])))) := by
  have h : integer (q.den : ℤ) = false :: natural q.den := by simp [integer]
  rw [fragment,h,framed,framed,OperandPad.input,tags_append,tags_append]
  simp only [List.append_assoc]
  rfl

theorem unit_spec (c : Place n) :
    Bounded (unit c) (source B U) (fragment (rat B c) (int U c))
      (18*(source B U).length+15) := by
  rw [fragment_eq]
  obtain ⟨hn,hd⟩ := read_pair B U c.1.2 c.2
  have hz := int_read B U c.2 c.1.1
  apply ((constant [true,true,true,false,true,false] _).seq (hz.seq (hn.seq
    ((constant [false,true,false,true,false] _).seq (hd.seq (stamp false _)))))).mono
  simp only [List.length_cons,List.length_nil]
  omega

def packet := (places n).flatMap fun c ↦ fragment (rat B c) (int U c)

def gather (d : ℕ) : BitRoutine where
  code := program (blocks unit (places d))
  fuel := fun l ↦ 1+l*l*(18*l+15)
  polynomial := ⟨1+X*X*(18*X+15),fun _ ↦ by simp⟩

theorem gathered : (gather n).Emits (source B U) (packet B U) := by
  have h := grouped unit (fun c ↦ fragment (rat B c) (int U c)) (places n) (unit_spec B U)
  rw [count] at h
  obtain ⟨t,ht,_⟩ := h.finish
  have hs : n*n ≤ (source B U).length := by rw [BasisFields.size]; omega
  have hn : n ≤ (source B U).length := (Nat.le_mul_self _).trans hs
  exact ⟨t,run_mono ht
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hn)) 1)⟩

end FlatnessBits.BasisTerms

/-! Feed all products for the basis columns to a fixed routine.
The output for a product consists of the exact (unreduced) integer
numerator and denominator of the corresponding FractionExpr node. -/
namespace FlatnessBits.BasisProducts
open Polynomial Binary OperandBundle OperandPad Conforti96 BasisTerms
attribute [local irreducible] FieldProduct.product

def pair := fork (field third) (field second)
def multiply := pair.seq (FieldProduct.product.seq SignedRow.signed)

theorem multiply_spec (q z : ℤ) :
    multiply.Emits (OperandPad.input 0 z q) (integer (q*z)) := by
  let w := WordShear.width 0 z q
  have h : EncodingSize.integer (q*z) ≤ w :=
    (RestoreSize.integer_mul q z).trans (Nat.le_add_left _ _)
  exact BitRoutine.chain (paired (copied (OperandRead.third_read 0 z q))
    (copied (OperandRead.second_read 0 z q))) (BitRoutine.chain (FieldProduct.emits w q z)
      (SignedRow.signed_spec w (q*z) h))

def reader := FieldBranch.branch MatrixCommit.copyBits multiply
abbrev Record := ℚ × ℤ × Bool

def record : Record → Bits
  | (q,z,true) => true :: OperandPad.input 0 z q.num
  | (q,_,false) => false :: integer q.den

def term (q : ℚ) (z : ℤ) : FractionExpr.Expr := .mul (.lit q) (.lit z)
def answer : Record → Bits
  | (q,z,true) => integer (FractionExpr.num (term q z))
  | (q,z,false) => integer (FractionExpr.den (term q z))

theorem read (r : Record) : reader.Emits (record r) (answer r) := by
  obtain ⟨q,z,b⟩ := r
  cases b with
  | false =>
    simp only [record,answer,term,FractionExpr.den,Rat.den_intCast,Nat.cast_one,mul_one]
    exact FieldBranch.selected MatrixCommit.copyBits multiply false (MatrixCommit.copy_spec _)
  | true =>
    simp only [record,answer,term,FractionExpr.num,Rat.num_intCast]
    exact FieldBranch.selected MatrixCommit.copyBits multiply true (multiply_spec q.num z)

def process : BitRoutine where
  code := FrameMachine.code true false reader.code
  fuel := fun l ↦ l*(2*l+4*reader.fuel l+2)+2
  polynomial := by
    obtain ⟨p,hp⟩ := reader.polynomial
    exact ⟨X*(2*X+4*p+2)+2,fun l ↦ by simp only [eval_add,eval_mul,eval_X,eval_ofNat,hp]⟩

theorem processed (rs : List Record) :
    process.Emits (rs.flatMap (frame ∘ record)) (rs.flatMap answer) := by
  obtain ⟨q,hq⟩ := reader.polynomial
  let p : Solver := ⟨reader.code,q⟩
  have h (r : Record) : p.Produces (record r) (answer r) :=
    BitRoutine.to_solver q hq (read r)
  have he := FrameMachine.list_spec false record answer rs h
  refine BitRoutine.from_solver (p := FrameMachine.listSolver false p) rfl ?_ he
  intro l
  simp only [FrameMachine.listSolver,p,process,eval_add,eval_mul,eval_X,eval_ofNat,hq]

variable {n : ℕ} (B : RationalBasis n) (U : Change n)
def entries (c : Place n) : List Record :=
  [(rat B c,int U c,true),(rat B c,int U c,false)]
def raw (e : FractionExpr.Expr) :=
  integer (FractionExpr.num e) ++ integer (FractionExpr.den e)
def terms (c : Place n) := term (rat B c) (int U c)
def output := (places n).flatMap (raw ∘ terms B U)

theorem written : process.Emits (packet B U) (output B U) := by
  have h := processed ((places n).flatMap (entries B U))
  rw [List.flatMap_assoc,List.flatMap_assoc] at h
  simpa only [entries,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    Function.comp_apply,record,answer,packet,fragment,output,raw,terms,Function.comp_def] using h

def routine (d : ℕ) := (BasisTerms.gather d).seq process

theorem emits : (routine n).Emits (BasisFields.source B U) (output B U) :=
  BitRoutine.chain (gathered B U) (written B U)

theorem same_fuel (d : ℕ) : (routine d).fuel = (routine 0).fuel := by
  simp only [routine,BitRoutine.seq,BasisTerms.gather]

theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d) (V : Change d),
    ∃ t, IndexedCode.compute (routine d) (BasisFields.source A V) = some (output A V,t) ∧
    (output A V).length < t ∧ t ≤ p.eval (A.encodingSize + RestoreSize.matrixSize V) := by
  obtain ⟨p,hp⟩ := (routine 0).polynomial
  refine ⟨p.comp (3*X),?_⟩
  intro d A V
  obtain ⟨t,h,hl,ht⟩ := IndexedCode.measured (emits A V)
  refine ⟨t,h,hl,ht.trans ?_⟩
  rw [same_fuel d,← hp,eval_comp,eval_mul,eval_ofNat,eval_X]
  apply evalMono
  rw [BasisFields.size]
  have := MatrixPackets.square V
  omega

end FlatnessBits.BasisProducts

namespace FlatnessBits.BasisProducts
open Conforti96 BasisTerms MatrixPackets
variable {n : ℕ} (B : RationalBasis n) (U : Change n)
def row (c : Fin n × Fin n) := List.ofFn fun k ↦ terms B U (c,k)

theorem expression (c : Fin n × Fin n) :
    (row B U c).foldr FractionExpr.Expr.add (.lit 0) = WordBasisColumns.entry B U c.1 c.2 := rfl

theorem value (c : Fin n × Fin n) :
    FractionExpr.val ((row B U c).foldr FractionExpr.Expr.add (.lit 0)) =
      RationalOrthogonal.columns B U c.1 c.2 :=
  WordBasisColumns.value B U c.1 c.2

theorem output_rows :
    output B U = (cells n).flatMap fun c ↦ (row B U c).flatMap raw := by
  rw [output,places,List.flatMap_assoc]
  apply congrArg (fun f : Fin n × Fin n → Bits ↦ (cells n).flatMap f)
  funext c
  simp only [row,ids,List.flatMap_map,Function.comp_def]
  have h : (List.ofFn (id : Fin n → Fin n)).map (fun k ↦ terms B U (c,k)) =
      List.ofFn fun k ↦ terms B U (c,k) := by rw [List.map_ofFn]; rfl
  rw [← h,List.flatMap_map]

def compiled (d : ℕ) :=
  let pre := SelectMatrix.indexedPreamble (BasisTerms.gather d).code
  pre ++ BinarySelect.relocate pre.length (SignedColumn.indexedFrame reader.code)

def budget (l : ℕ) :=
  let s := 1+l*l*(18*l+15)
  s*(2*s+4*reader.fuel s+2)+2 + ProgramChain.allowance l s + 1

theorem same_code (d : ℕ) : compiled d = (routine d).code := by
  simp only [compiled,SelectMatrix.preamble_eq,SignedColumn.same_code]
  rfl

theorem same_budget (d l : ℕ) : budget l = (routine d).fuel l := by
  simp only [budget,routine,BitRoutine.seq,BasisTerms.gather,process]

def eval (d : ℕ) (xs : Bits) := IndexedCode.evalCode (compiled d) xs (budget xs.length)
theorem exact_eval (d : ℕ) (xs : Bits) :
    eval d xs = IndexedCode.compute (routine d) xs := by
  rw [eval,same_code,same_budget d]
  rfl

end FlatnessBits.BasisProducts

namespace FlatnessBits.RawAdd
open Binary Polynomial MatrixProbe Stream BasisTerms OperandPad FractionExpr
open BasisProducts (raw)
attribute [local irreducible] FieldProduct.product FieldOps.sum BasisProducts.multiply

def add := BasisProducts.pair.seq (FieldOps.sum.seq SignedRow.signed)

theorem add_spec (x y : ℤ) : add.Emits (input 0 y x) (integer (x+y)) := by
  let w := WordShear.width 0 y x
  have h : EncodingSize.integer (x+y) ≤ w :=
    (RestoreSize.integer_add x y).trans (Nat.le_add_left _ _)
  exact BitRoutine.chain (OperandBundle.paired (OperandBundle.copied (OperandRead.third_read 0 y x))
    (OperandBundle.copied (OperandRead.second_read 0 y x))) (BitRoutine.chain
    (FieldOps.summed w x y) (SignedRow.signed_spec w (x+y) h))

def paired (i j : ℕ) := text [true,true,true,false,true,false] ⊙ₛ
  field j ⊙ₛ field i ⊙ₛ emitBit false
def single (i : ℕ) := text [true,false] ⊙ₛ field i ⊙ₛ emitBit false

abbrev Has (xs : Bits) (i : ℕ) (z : ℤ) :=
  Bounded (field i) xs (tags (integer z)) (6*xs.length+1)
def args (x y : ℤ) := true :: input 0 y x
def plain (z : ℤ) := false :: integer z

theorem pair_spec {xs : Bits} {i j : ℕ} {x y : ℤ} (hx : Has xs i x) (hy : Has xs j y) :
    Bounded (paired i j) xs (frame (args x y)) (12*xs.length+9) := by
  have e : frame (args x y) = [true,true,true,false,true,false] ++
      (tags (integer y) ++ (tags (integer x) ++ [false])) := by
    rw [args,MatrixPackets.framed,input,tags_append,tags_append]
    simp only [List.append_assoc]
    rfl
  rw [e]
  apply ((constant [true,true,true,false,true,false] _).seq (hy.seq (hx.seq (stamp false _)))).mono
  simp only [List.length_cons,List.length_nil]
  omega

theorem single_spec {xs : Bits} {i : ℕ} {x : ℤ} (hx : Has xs i x) :
    Bounded (single i) xs (frame (plain x)) (6*xs.length+4) := by
  rw [plain,MatrixPackets.framed]
  apply ((constant [true,false] _).seq (hx.seq (stamp false _))).mono
  simp only [List.length_cons,List.length_nil]
  omega

def loader (b : Block) : BitRoutine :=
  ⟨program b,fun l ↦ 36*l+28,36*X+28,fun _ ↦ by simp⟩

theorem loaded {b : Block} {xs ys : Bits} {t : ℕ} (h : Bounded b xs ys t)
    (ht : t ≤ 36*xs.length+27) : (loader b).Emits xs ys := by
  obtain ⟨v,hv,_⟩ := h.finish
  exact ⟨v,run_mono hv (show 1+t ≤ 36*xs.length+28 by omega)⟩

def three := loader (paired 0 3 ⊙ₛ paired 2 1 ⊙ₛ paired 1 3)
def two := loader (paired 0 1 ⊙ₛ single 2)

theorem prepare (x y : Expr) :
    three.Emits (raw x ++ raw y) (frame (args (num x) (den y)) ++
      (frame (args (num y) (den x)) ++ frame (args (den x) (den y)))) := by
  let xs := raw x ++ raw y
  have h₀ : Has xs 0 (num x) := found ⟨[],integer (den x) ++ raw y,rfl,by
    simp [xs,raw]⟩
  have h₁ : Has xs 1 (den x) := found ⟨[num x],raw y,rfl,by simp [xs,raw]⟩
  have h₂ : Has xs 2 (num y) := found ⟨[num x,den x],integer (den y),rfl,by simp [xs,raw]⟩
  have h₃ : Has xs 3 (den y) := found ⟨[num x,den x,num y],[],rfl,by simp [xs,raw]⟩
  exact loaded ((pair_spec h₀ h₃).seq ((pair_spec h₂ h₁).seq (pair_spec h₁ h₃))) (by unfold xs; omega)

theorem combine (a b c : ℤ) :
    two.Emits (integer a ++ (integer b ++ integer c))
      (frame (args a b) ++ frame (plain c)) := by
  let xs := integer a ++ (integer b ++ integer c)
  have h₀ : Has xs 0 a := found ⟨[],integer b ++ integer c,rfl,rfl⟩
  have h₁ : Has xs 1 b := found ⟨[a],integer c,rfl,by simp [xs]⟩
  have h₂ : Has xs 2 c := found ⟨[a,b],[],rfl,by simp [xs]⟩
  exact loaded ((pair_spec h₀ h₁).seq (single_spec h₂)) (by unfold xs; omega)

inductive Job where
  | binary (x y : ℤ)
  | copy (x : ℤ)

def request : Job → Bits
  | .binary x y => args x y
  | .copy x => plain x

def response (op : ℤ → ℤ → ℤ) : Job → Bits
  | .binary x y => integer (op x y)
  | .copy x => integer x

def batch (f : BitRoutine) : BitRoutine where
  code := FrameMachine.code true false f.code
  fuel := fun l ↦ l*(2*l+4*f.fuel l+2)+2
  polynomial := by
    obtain ⟨p,hp⟩ := f.polynomial
    exact ⟨X*(2*X+4*p+2)+2,fun l ↦ by simp only [eval_add,eval_mul,eval_X,eval_ofNat,hp]⟩

def switch (f : BitRoutine) := FieldBranch.branch MatrixCommit.copyBits f

theorem batch_spec (f : BitRoutine) (op : ℤ → ℤ → ℤ)
    (h : ∀ x y, f.Emits (input 0 y x) (integer (op x y))) (l : List Job) :
    (batch (switch f)).Emits (l.flatMap (frame ∘ request)) (l.flatMap (response op)) := by
  obtain ⟨p,hp⟩ := (switch f).polynomial
  let s : Solver := ⟨(switch f).code,p⟩
  have hr (j : Job) : s.Produces (request j) (response op j) := by
    apply BitRoutine.to_solver (a := switch f) p hp
    cases j with
    | binary x y => exact FieldBranch.selected MatrixCommit.copyBits f true (h x y)
    | copy x => exact FieldBranch.selected MatrixCommit.copyBits f false (MatrixCommit.copy_spec _)
  have he := FrameMachine.list_spec false request (response op) l hr
  refine BitRoutine.from_solver (p := FrameMachine.listSolver false s) rfl ?_ he
  intro n
  simp only [FrameMachine.listSolver,s,batch,eval_add,eval_mul,eval_X,eval_ofNat,hp]

def products := batch (switch BasisProducts.multiply)
def finish := batch (switch add)
def routine := three.seq (products.seq (two.seq finish))

theorem factors (x y : Expr) :
    products.Emits (frame (args (num x) (den y)) ++
      (frame (args (num y) (den x)) ++ frame (args (den x) (den y))))
      (integer (num x * den y) ++ (integer (num y * den x) ++ integer (den x * den y))) := by
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Function.comp_apply,request,
    response,products] using batch_spec BasisProducts.multiply (· * ·) BasisProducts.multiply_spec
      [.binary (num x) (den y),.binary (num y) (den x),.binary (den x) (den y)]

theorem final_pair (a b c : ℤ) :
    finish.Emits (frame (args a b) ++ frame (plain c)) (integer (a+b) ++ integer c) := by
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Function.comp_apply,request,
    response,finish] using batch_spec add (· + ·) add_spec [.binary a b,.copy c]

theorem emits (x y : Expr) :
    routine.Emits (raw x ++ raw y) (raw (.add x y)) :=
  BitRoutine.chain (prepare x y) (BitRoutine.chain (factors x y)
    (BitRoutine.chain (combine _ _ _) (final_pair _ _ _)))

theorem length (x : Expr) : (raw x).length ≤ 4*weight x := by
  obtain ⟨hp,hq⟩ := fits x
  simp only [raw,List.length_append,integer,List.length_cons,natural_length,
    EncodingSize.integer_eq] at *
  omega

theorem certified : ∃ p : Polynomial ℕ, ∀ x y : Expr, ∃ t,
    IndexedCode.compute routine (raw x ++ raw y) = some (raw (.add x y),t) ∧
    (raw (.add x y)).length < t ∧ t ≤ p.eval (weight x + weight y) := by
  obtain ⟨q,hq⟩ := routine.polynomial
  refine ⟨q.comp (4*X),?_⟩
  intro x y
  obtain ⟨t,h,hl,ht⟩ := IndexedCode.measured (emits x y)
  refine ⟨t,h,hl,ht.trans ?_⟩
  rw [← hq,eval_comp,eval_mul,eval_ofNat,eval_X,List.length_append,Nat.mul_add]
  exact evalMono _ (Nat.add_le_add (length x) (length y))

end FlatnessBits.RawAdd

namespace FlatnessBits.FractionStages
open RawAdd Binary FractionExpr Polynomial
open BasisProducts (raw)

/-- Execute each of the two stages with its own counter. -/
def table (start f : BitRoutine) :=
  let pre := SelectMatrix.indexedPreamble start.code
  pre ++ BinarySelect.relocate pre.length (SignedColumn.indexedFrame (switch f).code)

def fuel (start f : BitRoutine) (l : ℕ) :=
  let s := start.fuel l
  s*(2*s+4*(switch f).fuel s+2)+2 + ProgramChain.allowance l s+1

def stage (start f : BitRoutine) (xs : Bits) :=
  BinarySelect.trial (table start f) xs (fuel start f xs.length)

theorem stage_eq (start f : BitRoutine) (xs : Bits) :
    stage start f xs = IndexedCode.compute (start.seq (batch (switch f))) xs := by
  simp only [stage,BinarySelect.trial_eq,table,SelectMatrix.preamble_eq,SignedColumn.same_code,
    IndexedCode.compute,BitRoutine.seq,batch,ProgramChain.chain,BinarySelect.relocate,fuel]

def both (a b c d : BitRoutine) (xs : Bits) : Option (Bits × ℕ) := do
  let (ys,t) ← stage a b xs
  let (zs,u) ← stage c d ys
  return (zs,t+u)

def run := both three BasisProducts.multiply two RawAdd.add

def mid (x y : Expr) :=
  integer (num x * den y) ++ (integer (num y * den x) ++ integer (den x * den y))

theorem first (x y : Expr) :
    (three.seq products).Emits (raw x ++ raw y) (mid x y) :=
  BitRoutine.chain (prepare x y) (factors x y)

theorem second (x y : Expr) :
    (two.seq finish).Emits (mid x y) (raw (.add x y)) :=
  BitRoutine.chain (combine _ _ _) (final_pair _ _ _)

theorem bound (a b c d : BitRoutine) :
    ∃ p : Polynomial ℕ, ∀ xs ys zs : Bits,
    (a.seq (batch (switch b))).Emits xs ys →
    (c.seq (batch (switch d))).Emits ys zs →
    ∃ t, both a b c d xs = some (zs,t) ∧ zs.length < t ∧ t ≤ p.eval xs.length := by
  obtain ⟨p,hp⟩ := (a.seq (batch (switch b))).polynomial
  obtain ⟨q,hq⟩ := (c.seq (batch (switch d))).polynomial
  refine ⟨p+q.comp p,?_⟩
  intro xs ys zs h k
  obtain ⟨u,hu,h₁,h₂⟩ := IndexedCode.measured h
  obtain ⟨v,hv,h₃,h₄⟩ := IndexedCode.measured k
  refine ⟨u+v,?_,h₃.trans_le (Nat.le_add_left _ _),?_⟩
  · simp only [both,stage_eq,hu,hv,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · rw [← hp] at h₂
    rw [← hq] at h₄
    rw [eval_add,eval_comp]
    exact Nat.add_le_add h₂ (h₄.trans (evalMono q (h₁.le.trans h₂)))

attribute [local irreducible] RawAdd.three RawAdd.two RawAdd.add BasisProducts.multiply

theorem measured : ∃ p : Polynomial ℕ, ∀ x y : Expr, ∃ t,
    run (raw x ++ raw y) = some (raw (.add x y),t) ∧
    (raw (.add x y)).length < t ∧ t ≤ p.eval (weight x + weight y) := by
  obtain ⟨p,hp⟩ := bound three BasisProducts.multiply two RawAdd.add
  refine ⟨p.comp (4*X),?_⟩
  intro x y
  obtain ⟨u,hu,h₁,h₂⟩ := hp _ _ _ (first x y) (second x y)
  refine ⟨u,hu,h₁,h₂.trans ?_⟩
  rw [eval_comp,eval_mul,eval_ofNat,eval_X,List.length_append,Nat.mul_add]
  exact evalMono _ (Nat.add_le_add (RawAdd.length x) (RawAdd.length y))

end FlatnessBits.FractionStages

namespace FlatnessBits.FractionFold
open Polynomial FractionExpr Conforti96
open BasisProducts (raw)

def sum (es : List Expr) := es.foldr Expr.add (.lit 0)

/-- This stage takes separate records. The joins count tape transfers. -/
def runWith (f : Bits → Option (Bits × ℕ)) : List Bits → Option (Bits × ℕ)
  | [] => some (RoutineRun.attach (raw (.lit 0)) [])
  | x :: xs => do
    let (ys,t) ← runWith f xs
    let (zs,u) := WireWriter.join (x,0) (ys,t)
    let (out,v) ← f zs
    return (out,u+v)

theorem count (es : List Expr) : es.length+1 ≤ weight (sum es) := by
  induction es with
  | nil => simp [sum,weight]
  | cons x xs ih =>
    simp only [List.length_cons,sum,List.foldr_cons,weight] at *
    omega

theorem generic (f : Bits → Option (Bits × ℕ)) (q : Polynomial ℕ)
    (hq : ∀ x y : Expr, ∃ t, f (raw x ++ raw y) = some (raw (.add x y),t) ∧
    (raw (.add x y)).length < t ∧ t ≤ q.eval (weight x + weight y)) : ∃ p : Polynomial ℕ, ∀ es : List Expr, ∃ t,
    runWith f (es.map raw) = some (raw (sum es),t) ∧ t ≤ p.eval (weight (sum es)) := by
  let p := 8+8*X+q
  have h (es : List Expr) : ∃ t, runWith f (es.map raw) = some (raw (sum es),t) ∧
      t ≤ (es.length+1)*p.eval (weight (sum es)) := by
    induction es with
    | nil =>
      refine ⟨8,?_,?_⟩
      · rw [List.map_nil,runWith,RoutineRun.attached,List.append_nil]
        rfl
      · simp only [List.length_nil,zero_add,one_mul,p,eval_add,eval_mul,eval_ofNat,eval_X]
        omega
    | cons x xs ih =>
      obtain ⟨t,ht,hu⟩ := ih
      obtain ⟨v,hv,_,hw⟩ := hq x (sum xs)
      refine ⟨0+t+(2*((raw x).length+(raw (sum xs)).length)+3)+v,?_,?_⟩
      · simp only [List.map_cons,runWith,ht,WireWriter.join_eq,QueueFields.cat_spec,
          Option.bind_eq_bind,Option.bind_some,Option.pure_def,hv]
        rfl
      · have hw' : weight x + weight (sum xs) ≤ weight (sum (x::xs)) := by
          simp [sum,weight]
        have ha := hu.trans (Nat.mul_le_mul_left _ (evalMono p ((Nat.le_add_left _ _).trans hw')))
        have hb := hw.trans (evalMono q hw')
        have hc := RawAdd.length x
        have hd := RawAdd.length (sum xs)
        rw [List.length_cons,Nat.succ_mul (xs.length+1)]
        refine le_trans (b := t + p.eval (weight (sum (x::xs)))) ?_ (Nat.add_le_add_right ha _)
        simp only [p,eval_add,eval_mul,eval_ofNat,eval_X]
        omega
  refine ⟨X*p,fun es ↦ ?_⟩
  obtain ⟨t,ht,hu⟩ := h es
  refine ⟨t,ht,hu.trans ?_⟩
  rw [eval_mul,eval_X]
  exact Nat.mul_le_mul_right _ (count es)

def run := runWith FractionStages.run

theorem certified : ∃ p : Polynomial ℕ, ∀ es : List Expr, ∃ t,
    run (es.map raw) = some (raw (sum es),t) ∧ t ≤ p.eval (weight (sum es)) := by
  obtain ⟨q,h⟩ := FractionStages.measured
  exact generic _ q h

theorem entry : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (B : RationalBasis n) (U : Change n)
    (c : Fin n × Fin n), ∃ t,
    run ((BasisProducts.row B U c).map raw) = some (raw (WordBasisColumns.entry B U c.1 c.2),t) ∧
    t ≤ p.eval (B.encodingSize + RestoreSize.matrixSize U) := by
  obtain ⟨p,hp⟩ := certified
  refine ⟨p.comp (4+10*X),?_⟩
  intro n B U c
  obtain ⟨t,ht,hu⟩ := hp (BasisProducts.row B U c)
  refine ⟨t,ht,hu.trans ?_⟩
  rw [eval_comp,eval_add,eval_mul,eval_ofNat,eval_ofNat,eval_X]
  exact evalMono _ (WordBasisColumns.entry_weight B U c.1 c.2)

end FlatnessBits.FractionFold
