/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelInput

namespace FlatnessBits.LevelRecord

open QueueFields Binary PortBatch

def job (p a b : Bits) := frame (frame (p ++ a) ++ b)

/-- Append the child's translation to the shared substitution, then
write the nested field followed by the child system inside one frame. -/
def write (p a b : Bits) : Output :=
  let (x,t) := cat (p,0) (a,0)
  let (u,v) := framed x
  let (y,w) := cat (u,t+v) (b,0)
  let (z,k) := framed y
  (z,w+k)

theorem written (p a b : Bits) :
    write p a b = (job p a b,15*(p.length+a.length)+5*b.length+17) := by
  simp only [write,cat_spec,framed_spec,job,List.length_append,SystemFrames.frame_length]
  congr 1
  omega

theorem length (p a b : Bits) :
    (job p a b).length = 4*(p.length+a.length)+2*b.length+3 := by
  simp only [job,SystemFrames.frame_length,List.length_append]
  omega

def loop (p : Bits) : ℕ → Bits → Option Output
  | 0, _ => none
  | k+1, xs => do
    let ([more],ys,t) ← LevelCursor.probe xs | none
    if more then
      let (a,ws,u) ← LayerWireRead.splitInput ys
      let (b,zs,v) ← LayerWireRead.splitInput ws
      let (x,w) := write p a b
      let r ← loop p k zs
      return cat (x,t+u+v+w) r
    else
      let (x,w) := RoutineRun.attach [] []
      return (x,t+w)

theorem stop (p : Bits) (k : ℕ) : loop p (k+1) [] = some ([],5) := by
  simp [loop,LevelCursor.empty,RoutineRun.attached]

theorem nonempty (a xs : Bits) :
    LevelCursor.probe (frame a ++ xs) = some ([true],frame a ++ xs,4) := by
  cases a <;> rfl

def cost (p a b y : Bits) :=
  4+(3*a.length+2)+(3*b.length+2)+(15*(p.length+a.length)+5*b.length+17) +
    (2*((job p a b).length+y.length)+3)

theorem next (p a b : Bits) {xs y : Bits} {k t : ℕ} (ht : loop p k xs = some (y,t)) :
    loop p (k+1) (frame a ++ (frame b ++ xs)) =
      some (job p a b ++ y,t+cost p a b y) := by
  simp only [loop,nonempty,LayerWireRead.split_ok,written,ht,cat_spec,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def,↓reduceIte,cost]
  congr 2
  omega

end FlatnessBits.LevelRecord
