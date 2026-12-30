/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxDecode.Bounds

namespace CuttingStockProblem.Cells820.BoxDecode
open BitRun FlatnessBits
variable {m : ℕ} (p : CuttingStockProblem m)

/-- Representation of the abstract return value. -/
def encodeAnswer (u : Option (Option p.Roll)) :=
  u.map (Option.map (row p))

lemma encode_injective : Function.Injective (encodeAnswer p) := by
  intro u v h
  cases u with
  | none => cases v <;> simp_all [encodeAnswer]
  | some s =>
    cases v with
    | none => simp [encodeAnswer] at h
    | some t =>
      cases s <;> cases t <;> simp_all [encodeAnswer,(row_injective p).eq_iff]

/-- Semantic view for controllers stated over abstract rolls. Only
`read` runs on the bit machine. The inverse representation is a
mathematical interpretation, never a conversion or search on that path.
Its value off the image is immaterial for certified replies. -/
noncomputable def port (_a : Windows.Window p) (out : Word) :
    Option (Option p.Roll) × ℕ :=
  let r := read (ws p) out
  (Function.invFun (encodeAnswer p) r.out,r.steps)

theorem port_spec (e : Kernel) (he : e.certified (m+1)) (a : Windows.Window p)
    {out : Word} {k : ℕ} (hr : FlatnessBits.run e.code (Windows.payload p a)
      (e.fuel (Windows.payload p a).length) = some (out,k)) :
    (port p a out).1 = Windows.parse p a out ∧
    (port p a out).2 ≤ perCall m p.fieldBits ∧
    read (ws p) out = ⟨encodeAnswer p (port p a out).1,(port p a out).2⟩ := by
  obtain ⟨u,hp,_,ho,_,hb⟩ := read_run p e a he (ws p) List.length_ofFn hr
  change (read (ws p) out).out = encodeAnswer p (some u) at ho
  have hv : (port p a out).1 = some u := by
    change Function.invFun (encodeAnswer p) (read (ws p) out).out = some u
    rw [ho,Function.leftInverse_invFun (encode_injective p) (some u)]
  refine ⟨hv.trans hp.symm,hb,?_⟩
  rw [hv,← ho]
  rfl

end CuttingStockProblem.Cells820.BoxDecode
