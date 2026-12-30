/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TableWire

/-! Read exact signed rational fields from canonical tapes. -/
namespace FlatnessBits.FieldReader
open Stream SwapField TriplePad Binary Polynomial
open ReducedInput (width)
open FractionOps (loadCost)

def top := sign ⊙ₛ copyNat ⊙ₛ single ⊙ₛ digits
def bottom := single ⊙ₛ save ⊙ₛ copyNat ⊙ₛ SwapField.restore ⊙ₛ skip

def topCost (a : ℤ) (d : ℕ) :=
  1+(2+(2*(natural a.natAbs).length+(1+(3*d.size+1))))
def bottomCost (a : ℤ) (d : ℕ) :=
  1+(1+(2*(integer a).length+(2*(natural d).length+
    ((2+(3*a.natAbs.size+1))+(2*(integer a).length+1)))))

theorem top_run (a : ℤ) (d : ℕ) (tail : Bits) :
    run (program top) ((integer a ++ natural d) ++ tail) (topCost a d) =
      some (WordReader.input (width a d) a.natAbs,topCost a d) := by
  have h := complete ((read_sign (decide (a < 0))).seq
    ((echoed_nat a.natAbs []).seq (unit_zero.seq (read_digits d)))) tail
  rw [WordReader.input,Int.natAbs_natCast,show width a d - a.natAbs.size =
    d.size+1 by unfold width; omega]
  simpa only [top,topCost,zeros,List.nil_append,integer,Int.natAbs_natCast,
    decide_eq_false (not_lt.mpr (Int.natCast_nonneg a.natAbs)),List.singleton_append,
    List.cons_append,List.replicate_succ,List.append_assoc] using h

theorem bottom_run (a : ℤ) (d : ℕ) (tail : Bits) :
    run (program bottom) ((integer a ++ natural d) ++ tail) (bottomCost a d) =
      some (WordReader.input (width a d) d,bottomCost a d) := by
  have k := skipped a
  rw [← List.append_nil (integer a)] at k
  have h := complete (unit_zero.seq ((saved a).seq
    ((echoed_nat d _).seq (OperandPad.takeBack k)))) tail
  rw [WordReader.input,Int.natAbs_natCast,show width a d - d.size =
    a.natAbs.size+1 by unfold width; omega]
  simpa only [bottom,bottomCost,zeros,List.nil_append,List.append_nil,integer,
    Int.natAbs_natCast,decide_eq_false (not_lt.mpr (Int.natCast_nonneg d)),
    List.singleton_append,List.cons_append,List.append_assoc] using h

def signCode : Program :=
  [.pop false 4 1 2,.emit false 3,.emit true 3,.halt]

theorem signed_spec (b : Bool) (tail : Bits) :
    ReadDigits.trace signCode 3 ⟨0,b::tail,[],[]⟩ = some ([b],tail,3) := by
  cases b <;> rfl

def unsignedCursor (xs : Bits) : Option (Bits × ℕ) :=
  (ReadDigits.trace ReadDigits.code (2*xs.length) ⟨3,xs,[],[]⟩).map Prod.snd

theorem unsigned_spec (d : ℕ) (tail : Bits) :
    unsignedCursor (natural d ++ tail) = some (tail,3*d.size+2) := by
  have h := ReadDigits.nat_spec d tail
  unfold ReadDigits.nat at h
  unfold unsignedCursor
  cases e : ReadDigits.trace _ _ _ with
  | none => rw [e] at h; contradiction
  | some v =>
    rcases v with ⟨ds,ys,t⟩
    rw [e] at h
    simp at h
    simp [h.2.1,h.2.2]

def read : ReadSystem.Parser WordReduce.Fields := fun xs ↦ do
  let (x,t) ← OperandRead.load top xs
  let (y,u) ← OperandRead.load bottom xs
  let ([s],ys,r) ← ReadDigits.trace signCode 3 ⟨0,xs,[],[]⟩ | none
  let (zs,v) ← unsignedCursor ys
  let (rest,w) ← unsignedCursor zs
  return (⟨s,x,y⟩,rest,t+u+r+v+w)

def data (q : ℚ) := WordReduce.raw (width q.num q.den) q.num q.den

def cost (a : ℤ) (d : ℕ) :=
  (topCost a d+loadCost (width a d) a.natAbs) +
    (bottomCost a d+loadCost (width a d) d) +
    3+(3*a.natAbs.size+2)+(3*d.size+2)

theorem execution (q : ℚ) (tail : Bits) :
    read (rational q ++ tail) = some (data q,tail,cost q.num q.den) := by
  have l := OperandRead.read (top_run q.num q.den tail) (by
    simp only [topCost,List.length_append,integer,List.length_cons,natural_length]; omega)
    (by simp only [width,Int.natAbs_natCast]; omega)
  have r := OperandRead.read (bottom_run q.num q.den tail) (by
    simp only [bottomCost,List.length_append,integer,List.length_cons,natural_length]; omega)
    (by simp only [width,Int.natAbs_natCast]; omega)
  have hg : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
  simp only [read,rational,l,r,Option.bind_eq_bind,Option.bind_some]
  simp only [data,WordReduce.raw,hg,Nat.div_one,integer,List.cons_append,List.append_assoc,
    signed_spec,unsigned_spec,Option.bind_some,cost,Option.pure_def]

theorem represents (q : ℚ) :
    ∃ h : WordReduce.Valid (data q), WordReduce.pack _ h = q := by
  have ha := ReducedInput.num_size q.num q.den
  have hd : q.den.size + 1 ≤ width q.num q.den := by unfold width; omega
  refine ⟨WordReduce.valid _ _ _ ha hd q.den_ne_zero,?_⟩
  exact (WordReduce.pack_spec _ _ _ ha hd q.den_ne_zero
    (WordReduce.valid _ _ _ ha hd q.den_ne_zero)).trans (by simp)

theorem exact_cost (a : ℤ) (d : ℕ) :
    cost a d = 23*a.natAbs.size + 15*d.size + 42 := by
  simp only [cost,topCost,bottomCost,loadCost,width,integer,List.length_cons,natural_length,
    Int.natAbs_natCast]
  ring

theorem linear (q : ℚ) : cost q.num q.den ≤ 14*(rational q).length := by
  rw [exact_cost,rational,integer,List.length_append,List.length_cons,natural_length,natural_length]
  omega

open Conforti96 RationalOrthogonal
open ReadSystem (many)
variable {n : ℕ}

def rowCost (v : Vec n) := ∑ i, cost (v i).num (v i).den

theorem row_spec (v : Vec n) (tail : Bits) :
    many read n (rationals v ++ tail) =
      some ((fun i ↦ data (v i)),tail,rowCost v) := by
  induction n generalizing tail with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → WordReduce.Fields) = fun i ↦ data (v i) :=
      Subsingleton.elim _ _
    simp [many,rationals,e,rowCost]
  | succ n ih =>
    let w : Vec n := fun i ↦ v i.succ
    have h : rationals v = rational (v 0) ++ rationals w := by
      simp only [rationals,List.ofFn_succ,List.flatMap_cons,w]
    have e : Fin.cons (data (v 0)) (fun i ↦ data (w i)) = fun i ↦ data (v i) :=
      Fin.cons_self_tail (fun i ↦ data (v i))
    rw [h,List.append_assoc,many]
    simp only [execution,Option.bind_eq_bind,Option.bind_some,ih w tail,e,Option.pure_def]
    simp only [rowCost,Fin.sum_univ_succ,w]

theorem row_bound (v : Vec n) : rowCost v ≤ 14*(rationals v).length := by
  induction n with
  | zero => simp [rowCost]
  | succ n ih =>
    let w : Vec n := fun i ↦ v i.succ
    have h : rationals v = rational (v 0) ++ rationals w := by
      simp only [rationals,List.ofFn_succ,List.flatMap_cons,w]
    rw [h,List.length_append,Nat.mul_add,rowCost,Fin.sum_univ_succ]
    exact Nat.add_le_add (linear (v 0)) (ih w)

def Prefix (n : ℕ) (xs : Bits) : Prop := ∃ (v : Vec n) (tail : Bits), xs = rationals v ++ tail

def observed (n : ℕ) (xs : Bits) (h : Prefix n xs) :=
  (many read n xs).get (by
    obtain ⟨v,r,rfl⟩ := h
    rw [row_spec]; rfl)

theorem observed_spec (v : Vec n) (tail : Bits) (h : Prefix n (rationals v ++ tail)) :
    observed n (rationals v ++ tail) h = ((fun i ↦ data (v i)),tail,rowCost v) := by
  exact Option.get_of_eq_some _ (row_spec v tail)

theorem valid (xs : Bits) (h : Prefix n xs) (i : Fin n) :
    WordReduce.Valid ((observed n xs h).1 i) := by
  obtain ⟨v,r,rfl⟩ := h
  rw [observed_spec]
  obtain ⟨hv,_⟩ := represents (v i)
  exact hv

def unpack (n : ℕ) (xs : Bits) (h : Prefix n xs) : Vec n × Bits × ℕ :=
  let result := observed n xs h
  (fun i ↦ WordReduce.pack (result.1 i) (valid xs h i),result.2)

theorem unpack_spec (v : Vec n) (tail : Bits) (h : Prefix n (rationals v ++ tail)) :
    unpack n (rationals v ++ tail) h = (v,tail,rowCost v) := by
  have e := observed_spec v tail h
  apply Prod.ext
  · funext i
    obtain ⟨hv,he⟩ := represents (v i)
    exact (show ∀ f, f = data (v i) → ∀ hf, WordReduce.pack f hf = v i from by
      intro f hf
      subst f
      exact fun _ ↦ he) _ (congrFun (congrArg Prod.fst e) i) (valid _ h i)
  · change (observed n (rationals v ++ tail) h).2 = _
    rw [e]

theorem vector_bound (v : Vec n) : rowCost v ≤ 42 * EncodingSize.rationalVector v := by
  have h := row_bound v
  rw [rationals_length] at h
  have := vector_size_ge v
  omega

end FlatnessBits.FieldReader
