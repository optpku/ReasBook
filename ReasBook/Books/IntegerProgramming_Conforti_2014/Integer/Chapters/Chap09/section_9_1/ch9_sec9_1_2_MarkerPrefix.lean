/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerLimit

namespace FlatnessBits.MarkerPrefix
open SystemReader LiftPath BranchTape ResidualStorage Polynomial
variable {k : ℕ}

def Starts (k : ℕ) (xs : Bits) : Prop := ∃ (s : Input) (tail : Bits), xs = s.encode ++ tail ∧ s.n ≤ k

def result (k : ℕ) (xs : Bits) (h : Starts k xs) := (MarkerHeader.parse k xs).get (by
  obtain ⟨s,tail,rfl,hd⟩ := h
  rw [MarkerHeader.parse_spec s k hd tail]
  rfl)

theorem result_spec (s : Input) (tail : Bits) (hd : s.n ≤ k) (h : Starts k (s.encode ++ tail)) :
    result k (s.encode ++ tail) h = (FieldSystem.payload s,tail,MarkerHeader.cost s) :=
  Option.get_of_eq_some _ (MarkerHeader.parse_spec s k hd tail)

def decode (k : ℕ) (xs : Bits) (h : Starts k xs) : Input × Bits × ℕ :=
  let z := result k xs h
  (FieldSystem.pack z.1 (by
    obtain ⟨s,tail,rfl,hd⟩ := h
    simp only [z,result_spec s tail hd]
    exact FieldSystem.valid s),z.2)

theorem decoded (s : Input) (tail : Bits) (hd : s.n ≤ k) (h : Starts k (s.encode ++ tail)) :
    decode k (s.encode ++ tail) h = (s,tail,MarkerHeader.cost s) := by
  have e := result_spec s tail hd h
  have he : ∀ v : FieldSystem.Payload × Bits × ℕ, v = (FieldSystem.payload s,tail,MarkerHeader.cost s) →
      ∀ hv : FieldSystem.Valid v.1, (FieldSystem.pack v.1 hv,v.2) = (s,tail,MarkerHeader.cost s) := by
    intro v hv
    subst v
    intro hh
    exact Prod.ext (FieldSystem.packed s hh) rfl
  exact he _ e (by rw [e]; exact FieldSystem.valid s)

def read (k : ℕ) (xs : Bits) (h : Starts k xs) : Option (Residual k × Bits × ℕ) := do
  let (s,ys,t) := decode k xs h
  let (p,zs,u) ← ResidualPath.parse s.n k ys
  let (e,tail,v) ← ResidualFrame.parse zs
  return (⟨s,e,p⟩,tail,t+u+v)

theorem starts (r : Residual k) (tail : Bits) : Starts k (record r ++ tail) := by
  simp only [record,List.append_assoc]
  exact ⟨r.s,_,rfl,r.path.dimension⟩

theorem reads (r : Residual k) (tail : Bits) :
    ∃ t, (∀ h : Starts k (record r ++ tail), read k (record r ++ tail) h = some (r,tail,t)) ∧
      t ≤ 15*(record r).length := by
  obtain ⟨u,hu,bu⟩ := ResidualPath.reads _ _ r.path (ResidualFrame.pack r.ellipsoid ++ tail)
  refine ⟨MarkerHeader.cost r.s+u+(3*r.ellipsoid.elim 0 List.length+4),?_,?_⟩
  · simp only [record,List.append_assoc]
    intro h
    rw [read,decoded r.s _ r.path.dimension h]
    simp only [Option.bind_eq_bind,Option.bind_some,
      hu,ResidualFrame.exact,Option.pure_def]
  · have hs : MarkerHeader.cost r.s ≤ 15*r.s.encode.length := MarkerLimit.input r.s
    rw [record,List.length_append,List.length_append,ResidualFrame.length]
    omega

end FlatnessBits.MarkerPrefix
