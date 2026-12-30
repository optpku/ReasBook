/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectVector

/-! Consume consecutive rows while retaining the input suffix. -/
namespace FlatnessBits.FieldsPair
open Conforti96 RationalOrthogonal FieldReader Polynomial WordTableLimit RawCanonical
variable {n : ℕ}

def Ready (n : ℕ) (r : Option (Bits × ℕ)) :=
  ∃ (v : Vec n) (tail : Bits) (t : ℕ), r = some (rationals v ++ tail,t)

def consume (n : ℕ) (r : Option (Bits × ℕ)) (h : Ready n r) : Vec n × Bits × ℕ :=
  let z := r.get (by obtain ⟨_,_,_,e⟩ := h; rw [e]; rfl)
  let y := DirectVector.unpack n z.1 (by
    obtain ⟨v,tail,t,e⟩ := h
    exact ⟨v,tail,congrArg Prod.fst (Option.get_of_eq_some _ e)⟩)
  (y.1,y.2.1,z.2+y.2.2)

theorem consumed (v : Vec n) (tail : Bits) (t : ℕ)
    (h : Ready n (some (rationals v ++ tail,t))) :
    consume n (some (rationals v ++ tail,t)) h = (v,tail,t+rowCost v) := by
  simp only [consume,Option.get_some,DirectVector.unpack_spec]

def Two (n : ℕ) (r : Option (Bits × ℕ)) :=
  ∃ (v w : Vec n) (t : ℕ), r = some (rationals v ++ rationals w,t)

def first (n : ℕ) (r : Option (Bits × ℕ)) (h : Two n r) :=
  consume n r (by obtain ⟨v,w,t,e⟩ := h; exact ⟨v,rationals w,t,e⟩)

theorem first_spec (v w : Vec n) (t : ℕ) (h : Two n (some (rationals v ++ rationals w,t))) :
    first n (some (rationals v ++ rationals w,t)) h = (v,rationals w,t+rowCost v) :=
  consumed _ _ _ _

def both (n : ℕ) (r : Option (Bits × ℕ)) (h : Two n r) : Vec n × Vec n × ℕ :=
  let z := first n r h
  let y := consume n (some z.2) (by
    obtain ⟨v,w,t,rfl⟩ := h
    refine ⟨w,[],t+rowCost v,?_⟩
    simp only [z,first_spec,List.append_nil])
  (z.1,y.1,y.2.2)

theorem both_spec (v w : Vec n) (t : ℕ) (h : Two n (some (rationals v ++ rationals w,t))) :
    both n (some (rationals v ++ rationals w,t)) h = (v,w,t+rowCost v+rowCost w) := by
  have last (s : ℕ) (g : Ready n (some (rationals w,s))) :
      consume n (some (rationals w,s)) g = (w,[],s+rowCost w) := by
    revert g
    simpa only [List.append_nil] using consumed w [] s
  simp only [both,first_spec,last]

end FlatnessBits.FieldsPair
