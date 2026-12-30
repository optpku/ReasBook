/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Packing.Columns

namespace CuttingStockProblem.Cells820.Packing
open BitRun FlatnessBits

abbrev Line := List Signed × Signed

def sign (neg : Bool) (w : Word) : Signed := (neg && !w.isEmpty,w)
def capField (k : Key) : Column → Work Signed
  | .inl _ => pure (false,[])
  | .inr (r,_,w) => do return (false,if ← sameKey k r then w else [])

def makeField (k : Key) (neg : Bool) : Column → Work Signed
  | .inl v => do return sign neg (← fetch k v)
  | .inr (_,i,_) => do return sign neg (if ← sameKey k i then [true] else [])

def price : Column → Work Signed
  | .inl _ => pure (false,[true])
  | .inr _ => pure (false,[])

def line (cs : List Column) (f : Column → Work Signed) (b : Signed) : Work Line := do
  return (← visit f cs,b)

def pair (cs : List Column) (kw : Key × Word) : Work (List Line) := do
  let u ← line cs (makeField kw.1 false) (false,kw.2)
  let v ← line cs (makeField kw.1 true) (sign true kw.2)
  return [u,v]

def body (a : Source) (cs : List Column) : Work (List Line) := do
  let ks ← ids a.slots
  let w ← visit (fun k => line cs (capField k) (false,a.stock)) ks
  let ds ← indexed a.demand
  let g ← expand (pair cs) ds
  let b ← residual a.budget a.slots
  let t ← line cs price b
  let u ← copyOnto [t] g
  copyOnto u w

lemma negative (n : ℕ) : sign true n.bits = reprZ (-(n:ℤ)) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [sign,nonempty_bits (Nat.succ_pos n),reprZ,Int.natAbs_neg,Int.natAbs_natCast,
      decide_eq_true (show -((n+1:ℕ):ℤ) < 0 by omega)]
    rfl

variable {m : ℕ} (p : CuttingStockProblem m) (q : Job p) (B : ℕ)

def realize (r : Dense.Row (Col p q)) : Line :=
  (List.ofFn (fun j => reprZ (r.1 ((number p q).symm j))),reprZ r.2)

lemma line_eq {f : Column → Work Signed} {a : Col p q → ℤ} {v : Signed} {b : ℤ}
    (ha : ∀ j, (f (column p q j)).out = reprZ (a j)) (hb : v = reprZ b) :
    (line (order p q) f v).out = realize p q (a,b) := by
  simp only [line,order,realize,visit_spec,bind_out,pure_out,List.map_ofFn,Function.comp_def,ha,hb]

lemma cap_eq (i : Fin q.2) :
    (line (order p q) (capField (key i.val)) (false,p.stockWidth.bits)).out =
      realize p q (widthRow p q i,p.stockWidth) := by
  apply line_eq _ _ _ (reprN _).symm
  rintro (j|⟨r,k⟩)
  · rfl
  · simp only [capField,column,same_eq,bind_out,pure_out,decide_eq_true_eq,widthRow]
    by_cases h : i = r
    · subst r; simp
    · simp [Ne.symm h,show i.val ≠ r.val from fun e => h (Fin.ext e)]; rfl

lemma make_eq (i : Fin m) (j : Col p q) (neg : Bool) :
    (makeField (key i.val) neg (column p q j)).out =
      sign neg (production p q i j).natAbs.bits := by
  rcases j with j|⟨r,k⟩
  · simp only [makeField,column,vec,fetch_eq,bind_out,pure_out,production,Int.natAbs_natCast]
  · simp only [makeField,column,bind_out,pure_out,same_eq,decide_eq_true_eq,production]
    by_cases h : i = k
    · subst k; simp
    · simp [Ne.symm h,show i.val ≠ k.val from fun e => h (Fin.ext e)]

lemma pair_eq (i : Fin m) :
    (pair (order p q) (key i.val,(p.demand i).bits)).out =
    (Dense.both (production p q i) (p.demand i)).map (realize p q) := by
  have hp (j : Col p q) : ((production p q i j).natAbs : ℤ) = production p q i j := by
    rw [Int.natCast_natAbs,abs_of_nonneg]
    rcases j with j|⟨r,k⟩
    · simp [production]
    · simp [production]; split <;> norm_num
  simp only [pair,bind_out,pure_out,Dense.both,List.map_cons,List.map_nil]
  congr 1
  · apply line_eq _ _ _ (reprN _).symm
    intro j
    rw [make_eq,← hp j,Int.natAbs_natCast,reprN]
    rfl
  · congr 1
    apply line_eq _ _ _ (negative _)
    intro j
    rw [make_eq,negative,hp]

lemma price_eq :
    (line (order p q) price (reprZ ((B:ℤ)-q.2))).out =
      realize p q (cost p q,(B:ℤ)-q.2) := by
  apply line_eq _ _ _ rfl
  rintro (i|i) <;> simp only [price,column,pure_out,cost] <;> decide

lemma body_eq : (body (source p q B) (order p q)).out =
    (systemRows p q B).map (realize p q) := by
  simp only [body,source,vec,bind_out,ids_spec (key_length _),visit_spec,List.map_ofFn,
    Function.comp_def,cap_eq,indexed_ok,expand_spec,List.flatMap_def,pair_eq,
    residual_ok,price_eq,copy_spec]
  have one {α β : Type} (xs : List α) (f : α → β) :
      xs.flatMap (fun i => [f i]) = xs.map f := by induction xs <;> simp_all
  rw [systemRows,one]
  simp only [List.map_append,List.map_flatMap,List.map_cons,List.map_nil,
    List.finRange,List.map_ofFn,Function.comp_def,List.append_assoc]
  simp [List.flatMap_def,Function.comp_def]

end CuttingStockProblem.Cells820.Packing
