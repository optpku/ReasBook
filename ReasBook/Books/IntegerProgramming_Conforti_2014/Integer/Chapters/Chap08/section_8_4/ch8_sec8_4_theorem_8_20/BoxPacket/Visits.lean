/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxPacket.Cost

namespace CuttingStockProblem.Cells820.BoxPacket
open BitRun FlatnessBits Packing Windows

variable {m : ℕ} (p : CuttingStockProblem m)

def preparation (a : Window p) :=
  (encode (BitRun.input p) (endpoints p a)).steps

/-- Sum at the visit sites, allowing repeats and early termination. -/
def accumulated (as : List (Window p)) := (as.map (charge p)).sum

lemma accumulated_cons (a : Window p) (as : List (Window p)) :
    accumulated p (a::as) = charge p a + accumulated p as := rfl

lemma accumulated_append (as bs : List (Window p)) :
    accumulated p (as ++ bs) = accumulated p as + accumulated p bs := by
  simp [accumulated]

theorem accumulated_le (as : List (Window p)) :
    accumulated p as ≤ as.length * single m p.fieldBits := by
  induction as with
  | nil => simp [accumulated]
  | cons a as ih =>
    rw [accumulated_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (charge_le p a)

/-- Optional independent list traversal. Its overhead is separate from
the sum when calls are already dispatched by a client loop. -/
def batch (input : Word) (es : List Ranges) : Work (List Bits) :=
  visit (transmit input) es

theorem batch_eq (as : List (Window p)) :
    let run := batch (BitRun.input p) (as.map (endpoints p))
    run.out = as.map (Windows.payload p) ∧
      run.steps = 1 + 3*as.length + accumulated p as := by
  simp only [batch,visit_spec,visit_steps,List.length_map,List.map_map,Function.comp_def,
    transmit_eq,accumulated]
  exact ⟨trivial,rfl⟩

/-- Compatibility with the existing query, independent of kernel
certification. Use exactly the bytes produced by the metered program. -/
theorem query_input (a : Window p) (e : Kernel) :
    Windows.query p a e = (do
      let req := (transmit (BitRun.input p) (endpoints p a)).out
      let (out,k) ← FlatnessBits.run e.code req (e.fuel req.length)
      let ans ← Windows.parse p a out
      return (ans,⟨1,req.length,out.length,k⟩)) := by
  rw [transmit_eq]
  rfl

/-- Each successful call has the same lengths whether or not the
solver is certified. Count a negative answer as a full visit too. -/
lemma query_charge (a : Window p) (e : Kernel) {u : Option p.Roll} {b : Bill}
    (h : Windows.query p a e = some (u,b)) :
    b.calls = 1 ∧ charge p a = preparation p a + 2*b.sent + 3 := by
  unfold Windows.query at h
  cases hx : FlatnessBits.run e.code (Windows.payload p a) (e.fuel (Windows.payload p a).length) with
  | none => simp [hx] at h
  | some z =>
    obtain ⟨o,k⟩ := z
    cases hy : Windows.parse p a o with
    | none => simp [hx,hy] at h
    | some v =>
      simp [hx,hy] at h
      obtain ⟨rfl,rfl⟩ := h
      refine ⟨rfl,?_⟩
      simp only [charge,transmit_steps,preparation]
      omega

theorem collect_charge (e : Kernel) (as : List (Window p)) {L : p.Plan} {b : Bill}
    (h : Windows.collect p e as = some (L,b)) :
    b.calls = as.length ∧
      accumulated p as = (as.map (preparation p)).sum + 2*b.sent + 3*b.calls := by
  induction as generalizing L b with
  | nil =>
    simp [Windows.collect] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [accumulated]
  | cons a as ih =>
    cases hu : Windows.query p a e with
    | none => simp [Windows.collect,hu] at h
    | some x =>
      obtain ⟨u,c⟩ := x
      obtain ⟨hu',hc⟩ := query_charge p a e hu
      cases hv : Windows.collect p e as with
      | none => simp [Windows.collect,hu,hv] at h
      | some y =>
        obtain ⟨v,d⟩ := y
        obtain ⟨hv',hd⟩ := ih hv
        simp [Windows.collect,hu,hv] at h
        obtain ⟨rfl,rfl⟩ := h
        simp only [Bill.plus,List.length_cons,accumulated_cons,List.map_cons,List.sum_cons]
        constructor <;> omega

end CuttingStockProblem.Cells820.BoxPacket
