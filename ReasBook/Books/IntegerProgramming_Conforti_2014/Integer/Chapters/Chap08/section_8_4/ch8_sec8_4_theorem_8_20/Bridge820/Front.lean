/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Bridge820.Input
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxControl.Limit
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxPacket.Tagged
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.TagBuild.Bound

namespace CuttingStockProblem.Cells820.Bridge820
open BitRun BoxControl FlatnessBits Polynomial

abbrev Logbook := Meter ℕ

def query (x : Word) (widths : Vec) (e : Kernel) (a : BoxPacket.Ranges) :
    Option (Option Vec × Logbook) := do
  let req := BoxPacket.port x a
  let n := Control.count req.1
  let f := Control.deadline n.1 e.terms
  let (out,k) ← FlatnessBits.run e.code req.1 f.1
  let ans := BoxDecode.read widths out
  let s ← ans.out
  return (s,⟨⟨1,n.1,out.length,k⟩,n.2+f.2+6,req.2,ans.steps⟩)

def join (b c : Logbook) (n : ℕ) : Logbook :=
  ⟨b.wire.plus c.wire,b.steps+c.steps+n,b.packet+c.packet,b.reply+c.reply⟩

def collect (x : Word) (widths : Vec) (e : Kernel) :
    List BoxPacket.Ranges → Option (List Vec × Logbook)
  | [] => some ([],⟨⟨0,0,0,0⟩,1,0,0⟩)
  | a::as => do
    let (s,b) ← query x widths e a
    let (t,c) ← collect x widths e as
    match s with
    | none => return (t,join b c 3)
    | some y => return (y::t,join b c 4)

def first (m : ℕ) (x : Word) (widths : Vec) (d : Control.Deck) :
    Option (List Vec × Logbook × ℕ) := do
  let ls := TagBuild.run x
  let k := Control.fetch (m+1) d
  let (t,c) ← collect x widths k.1 ls.out
  return (t,c.tick (k.2+2),ls.steps)

variable {m : ℕ} (p : CuttingStockProblem m)

/-- Abstract port for simulation only. No inverse is used by query or collect. -/
noncomputable def ports :=
  connect p (fun a => BoxPacket.port (input p) (BoxPacket.endpoints p a)) (BoxDecode.port p)

noncomputable def reader (m : ℕ) : Polynomial ℕ :=
  C 1 + C (m+1) * (C 2 * X + C 2) + C (2*m+4)

theorem ports_spec (e : Kernel) (he : e.certified (m+1)) (a : Windows.Window p) :
    Charges p (ports p) e a ((BoxPacket.visitPoly m).eval p.fieldBits)
      ((reader m).eval p.fieldBits) := by
  refine ⟨⟨BoxPacket.port_eq p a,fun _ _ hr => (BoxDecode.port_spec p e he a hr).1⟩,
    BoxPacket.port_poly p a,?_⟩
  intro out k hr
  simp only [reader,eval_add,eval_mul,eval_C,eval_X]
  exact (BoxDecode.port_spec p e he a hr).2.1

theorem query_eq (e : Kernel) (he : e.certified (m+1)) (a : Windows.Window p) :
    query (input p) (ws p) e (TagBuild.table p a) =
    (invoke p (ports p) e a).map (fun z => (z.1.map (BoxDecode.row p),z.2)) := by
  change query _ _ _ (BoxPacket.endpoints p a) = _
  unfold query invoke
  simp only [ports,connect,BoxPacket.port_eq,Control.count_eq,(clock_spec p e a).1]
  cases hr : FlatnessBits.run e.code (Windows.payload p a)
      (e.fuel (Windows.payload p a).length) with
  | none => rfl
  | some z =>
    obtain ⟨out,k⟩ := z
    simp only [bind, Option.bind, (BoxDecode.port_spec p e he a hr).2.2]
    cases (BoxDecode.port p a out).1 <;> simp [BoxDecode.encodeAnswer]

theorem collect_eq (e : Kernel) (he : e.certified (m+1)) (as : List (Windows.Window p)) :
    collect (input p) (ws p) e (as.map (TagBuild.table p)) =
    (gather p (ports p) e as).map (fun z => (z.1.map (BoxDecode.row p),z.2)) := by
  induction as with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,collect,query_eq p e he,ih,gather]
    cases invoke p (ports p) e a with
    | none => rfl
    | some z =>
      obtain ⟨(_|s),b⟩ := z <;> cases gather p (ports p) e l <;> rfl

theorem first_eq (bank : Bank m) (ok : Certified bank) :
    first m (input p) (ws p) (Control.deck bank) =
      (BoxControl.run p (ports p) (Control.deck bank) (Windows.windows p)).map
        (fun z => (z.1.map (BoxDecode.row p),z.2,(TagBuild.run (input p)).steps)) := by
  unfold first BoxControl.run
  simp only [select_eq,TagBuild.run_out,collect_eq p _ (ok (Windows.slot m))]
  cases gather p (ports p) (bank (Windows.slot m)) (Windows.windows p) <;> rfl

end CuttingStockProblem.Cells820.Bridge820
