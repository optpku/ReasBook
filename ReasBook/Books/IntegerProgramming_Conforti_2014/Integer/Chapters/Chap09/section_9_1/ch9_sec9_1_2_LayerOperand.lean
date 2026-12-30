/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerAssemble

namespace FlatnessBits.LayerOperand
open LiftPath BranchTape LayerCells LayerTask
open ResidualStorage (record)
variable {k : ℕ} {r : Residual k} {raw : Bits}
local instance : ReturnControl.Driver := LayerFeed.driver

/-- The source computation on one record. Only the old measured calls
are counted here. Record assembly and decoding still need compilation. -/
def finish (r : Residual k) (bs : Bits) : Option (Bits × ℕ) := do
  let (flag,ys,j) ← TagReader.tag bs
  if flag then
    let (d, tail, i) ← ReadSystem.many CompactSigned.int r.s.n ys
    let f ← TagReader.finish tail
    let (vs, w) ← ReturnControl.expand r.s d
    return (true :: pack (LayerChild.rows r vs), j + i + f + w)
  else
    return (false :: (List.replicate r.s.n true ++
      false :: (ResidualPath.encode r.path ++ ys)), j)

def source (r : Residual k) (hr : MarkerResidual.Active r) := do
  let (ys, t) ← HaltResidual.answer r hr
  let (raw, u) ← finish r ys
  return (raw, t + u)

theorem readAnswer (hr : MarkerResidual.Active r) {ys : Bits} (h : Answered r ys) :
    ∃ t, HaltResidual.answer r hr = some (ys,t) := by
  obtain ⟨xs, w, hx, hn, hu⟩ := h
  rw [HaltResidual.answer_eq, MarkerResidual.emitted r hr hx hn,
    ← HaltEllipsoid.onTape_eq, hu, Option.map_some]
  exact ⟨_, rfl⟩

theorem computed (hr : MarkerResidual.Active r) (h : Reply r raw) :
    ∃ t, source r hr = some (raw,t) := by
  cases h with
  | point z ha =>
    obtain ⟨t,ht⟩ := readAnswer hr ha
    exact ⟨t+1, by rw [source, ht]; rfl⟩
  | split d vs w ha he =>
    obtain ⟨t,ht⟩ := readAnswer hr ha
    obtain ⟨i, hi, _⟩ := CertificateReader.body d.val
    rw [← CompactSigned.int_eq] at hi
    refine ⟨t+(1+i+2+w), ?_⟩
    simp only [source,ht,Option.bind_eq_bind,Option.bind_some,finish,TagReader.tag_cons,hi,TagReader.end_test,
      ↓reduceIte,he,Option.pure_def]

def Valid (k : ℕ) (x : Bits) :=
  ∀ r : Residual k, ∀ ys t, ResidualStorage.parse k x = some (r,ys,t) → MarkerResidual.Active r

def read (k : ℕ) (x : Bits) (h : Valid k x) : Option (Bits × ℕ) :=
  match he : ResidualStorage.parse k x with
  | none => none
  | some (r,ys,t) => (source r (h r ys t he)).map (fun a ↦ (a.1, t + a.2))

theorem legal (hr : MarkerResidual.Active r) : Valid k (record r) := by
  intro s ys u h
  obtain ⟨t,ht,_⟩ := ResidualStorage.reads k r []
  rw [List.append_nil] at ht
  rw [ht] at h
  cases h
  exact hr

theorem read_record (hr : MarkerResidual.Active r) (h : Reply r raw) :
    ∃ t, read k (record r) (legal hr) = some (raw,t) := by
  obtain ⟨t,ht,_⟩ := ResidualStorage.reads k r []
  rw [List.append_nil] at ht
  obtain ⟨u,hu⟩ := computed hr h
  refine ⟨t+u, ?_⟩
  rw [read]
  split <;> rename_i e <;> rw [ht] at e <;> cases e
  rw [hu]
  rfl

end FlatnessBits.LayerOperand
