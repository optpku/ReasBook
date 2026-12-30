/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Packing.Feed
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Windows.Wire

namespace CuttingStockProblem.Cells820.BoxPacket
open BitRun FlatnessBits Packing Windows

/-- Endpoints in solver column order, slack first. These are supplied
by the label stage. Both fields are unsigned, canonical bit lists. -/
abbrev Ranges := List (Word × Word)
abbrev IndexedRange := Packing.Key × Word × Word

def mark (k : Packing.Key) : Ranges → Work (List IndexedRange)
  | [] => pure []
  | e::es => do return (k,e)::(← mark (()::k) es)

def unmark (z : Signed) : Signed := (false,z.2)

/-- The two inequality normals are opposite unit vectors. Negating
the lower endpoint must also preserve the unique encoding of zero. -/
def facets (ks : List Packing.Key) (u : IndexedRange) : Work (List Line) := do
  let neg ← unitLine ks u.1
  let pos ← visit (fun x => pure (unmark x)) neg.1
  return [(pos,false,u.2.2),(neg.1,sign true u.2.1)]

/-- Each width column contains one entry for the material balance. -/
def widthCol (w : Word) : Column := .inl [w]

def material (input : Word) : Work (List Column × Word) := do
  let sw ← parseWord input
  let v ← parseVec sw.2
  let w ← trim sw.1
  let ws ← visit trim v.1
  let cs ← visit (fun x => pure (widthCol x)) ([true]::ws)
  return (cs,w)

def assemble (input : Word) (es : Ranges) : Work (List Column × List Line) := do
  let r ← material input
  let ks ← ids es
  let prefixRows ← visit (unitLine ks) ks
  let indexedRows ← mark [] es
  let faces ← expand (facets ks) indexedRows
  let eqs ← pair r.1 ([],r.2)
  let bodyRows ← copyOnto eqs faces
  return (r.1,← copyOnto bodyRows prefixRows)

def encode (input : Word) (es : Ranges) : Work Bits := do
  let r ← assemble input es
  serialize r.1 r.2

def transmit (input : Word) (es : Ranges) : Work Bits := do
  transfer (← encode input es)

variable {m : ℕ} (p : CuttingStockProblem m) (a : Window p)

def interval (i : Axis m) : Word × Word :=
  ((Windows.lower (m+2) p.stockWidth (target p a i)).bits,
   (Windows.upper (m+2) p.stockWidth (target p a i)).bits)

def endpoints : Ranges := List.ofFn fun i => interval p a (finSuccEquiv m i)

def columns := List.ofFn fun i => widthCol (rate p (finSuccEquiv m i)).bits

def present (r : Dense.Row (Axis m)) : Line :=
  (List.ofFn fun j => reprZ (r.1 (finSuccEquiv m j)),reprZ r.2)

lemma marks {n : ℕ} (f : Fin n → Word × Word) :
    (mark [] (List.ofFn f)).out = List.ofFn fun i => (Packing.key i.val,f i) := by
  have h (k : ℕ) : (mark (Packing.key k) (List.ofFn f)).out =
      List.ofFn fun i => (Packing.key (k+i.val),f i) := by
    induction n generalizing k with
    | zero => simp [mark]
    | succ n ih =>
      rw [List.ofFn_succ,mark,bind_out,pure_out,
        show ()::Packing.key k = Packing.key (k+1) by simp [Packing.key,List.replicate_succ],
        ih,List.ofFn_succ]
      simp [Nat.add_assoc,Nat.add_comm 1]
  simpa [show Packing.key 0 = [] by rfl] using h 0

lemma material_eq : (material (BitRun.input p)).out = (columns p,p.stockWidth.bits) := by
  have hw (i : Fin m) : p.width i < 2^p.fieldBits :=
    (p.width_le_stockWidth i).trans_lt (fieldW p)
  simp only [material,BitRun.input,bind_out,pure_out,parseWord_spec,parseVec_spec,
    ws,stock,Packing.normalize hw,trim_bits,CuttingStockProblem.Binary.value_word _ _ (fieldW p)]
  rw [columns,List.ofFn_succ]
  simp [visit_spec,Packing.vec,List.map_ofFn,Function.comp_def,rate,Nat.one_bits]

lemma balance_eq :
    (pair (columns p) ([],p.stockWidth.bits)).out =
      (Dense.both (fun i => rate p i) p.stockWidth).map (present (m:=m)) := by
  simp only [pair,line,bind_out,pure_out,visit_spec,columns,List.map_ofFn,Function.comp_def,
    widthCol,makeField,fetch,List.headD_cons,Dense.both,List.map_cons,List.map_nil,present,negative,reprN]
  rfl

end CuttingStockProblem.Cells820.BoxPacket
