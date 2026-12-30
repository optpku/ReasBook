/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StreamedRow
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerRows

namespace FlatnessBits.DirectBody
open Conforti96.RationalOrthogonal MarkerRows FieldReader
variable {n : ℕ} {ms xs : Bits}

def Starts (n : ℕ) (ms xs : Bits) : Prop :=
  ∃ (m : ℕ) (A : Fin m → Vec n) (b : Fin m → ℚ) (tail : Bits),
    ms = markers m ∧ xs = matrix A ++ (rationals b ++ tail)

theorem more (m : ℕ) : markers (m+1) = true::markers m := by
  rw [markers,List.replicate_succ,List.cons_append]; rfl

theorem stop (h : Starts n (false::ms) xs) : ms = [] := by
  obtain ⟨m,A,b,tail,e,_⟩ := h
  cases m with
  | zero => exact (List.cons.inj e).2
  | succ m => rw [more] at e; cases e

theorem nonempty (h : Starts n [] xs) : False := by
  obtain ⟨m,A,b,tail,e,_⟩ := h
  simp [markers] at e

theorem decompose (h : Starts n (true::ms) xs) :
    ∃ (m : ℕ) (v : Vec n) (A : Fin m → Vec n) (b : Fin m → ℚ) (q : ℚ) (tail : Bits),
    ms = markers m ∧ xs = rationals v ++ (matrix A ++ (rationals b ++ (rational q ++ tail))) := by
  obtain ⟨m,A,b,tail,e,rfl⟩ := h
  cases m with
  | zero => simp [markers] at e
  | succ m =>
    rw [more] at e
    refine ⟨m,A 0,Fin.tail A,Fin.init b,b (Fin.last m),tail,(List.cons.inj e).2,?_⟩
    rw [matrix,List.ofFn_succ,List.flatMap_cons,split_rhs,List.append_assoc,List.append_assoc]
    rfl

theorem head (h : Starts n (true::ms) xs) : StreamedRow.Starts n xs := by
  obtain ⟨_,v,_,_,_,_,_,e⟩ := decompose h
  exact ⟨v,_,e⟩

theorem tail (h : Starts n (true::ms) xs) :
    Starts n ms (StreamedRow.row n xs (head h)).2.1 := by
  obtain ⟨m,v,A,b,q,ys,rfl,rfl⟩ := decompose h
  simp only [StreamedRow.exact]
  exact ⟨m,A,b,rational q ++ ys,rfl,rfl⟩

abbrev Checked (n : ℕ) (ms xs : Bits) :=
  {z : Body n × Bits × ℕ // walk n ms xs = some z}

theorem rhs (h : Starts n (true::ms) xs)
    (z : Checked n ms (StreamedRow.row n xs (head h)).2.1) : DirectFields.Starts z.val.2.1 := by
  obtain ⟨m,v,A,b,q,ys,rfl,rfl⟩ := decompose h
  obtain ⟨⟨r,x,t⟩,e⟩ := z
  simp only [StreamedRow.exact,walk_spec] at e
  cases e
  exact ⟨q,ys,rfl⟩

def flag (b : Bool) (ms : Bits) :=
  (ReadDigits.trace signCode 3 ⟨0,b::ms,[],[]⟩).get (by rw [signed_spec]; rfl)

theorem flag_eq (b : Bool) (ms : Bits) : flag b ms = ([b],ms,3) :=
  Option.get_of_eq_some _ (signed_spec b ms)

theorem finish (h : Starts n (true::ms) xs)
    (z : Checked n ms (StreamedRow.row n xs (head h)).2.1) :
    let row := StreamedRow.row n xs (head h)
    let r := z.val.1
    let q := StreamedRow.take z.val.2.1 (rhs h z)
    walk n (true::ms) xs = some (⟨r.m+1,Fin.cons row.1 r.entries,Fin.snoc r.rhs q.1⟩,
      q.2.1,(flag true ms).2.2+row.2.2+z.val.2.2+q.2.2) := by
  obtain ⟨m,v,A,b,q,ys,rfl,rfl⟩ := decompose h
  obtain ⟨⟨r,x,t⟩,e⟩ := z
  simp only [StreamedRow.exact,walk_spec] at e
  cases e
  dsimp only
  rw [walk,signed_spec]
  simp only [Cursor.read_eq,row_spec,Option.bind_eq_bind,Option.bind_some,walk_spec,
    execution,Option.pure_def,flag_eq,StreamedRow.exact,StreamedRow.take_spec]

def peek (ms : Bits) (h : ms ≠ []) : Bool × Bits × ℕ :=
  let a := (ReadDigits.trace signCode 3 ⟨0,ms,[],[]⟩).get (by
    cases ms with
    | nil => contradiction
    | cons b ys => rw [signed_spec]; rfl)
  (a.1.headD false,a.2)

theorem peek_cons (b : Bool) (ys : Bits) (h : b::ys ≠ []) :
    peek (b::ys) h = (b,ys,3) := by
  simp only [peek,Option.get_of_eq_some _ (signed_spec b ys)]
  rfl

theorem hasFlag (h : Starts n ms xs) : ms ≠ [] := by
  intro e
  subst ms
  exact nonempty h

theorem live (h : Starts n ms xs) (b : Bool) (ys : Bits) (u : ℕ)
    (e : peek ms (hasFlag h) = (b,ys,u)) : ms = b::ys ∧ u = 3 := by
  cases ms with
  | nil => exact (nonempty h).elim
  | cons c zs =>
    rw [peek_cons] at e
    cases e
    exact ⟨rfl,rfl⟩

theorem moved (h : Starts n ms xs) (b : Bool) (ys : Bits) (u : ℕ)
    (e : peek ms (hasFlag h) = (b,ys,u)) : Starts n (b::ys) xs :=
  (live h b ys u e).1 ▸ h

def consume (n : ℕ) (ms xs : Bits) (h : Starts n ms xs) : Checked n ms xs :=
  match e : peek ms (hasFlag h) with
  | (false,ys,u) =>
    ⟨(⟨0,Fin.elim0,Fin.elim0⟩,xs,u),by
      obtain ⟨hms,hu⟩ := live h false ys u e
      have hy := stop (moved h false ys u e)
      rw [hms,hy,hu,walk,signed_spec]⟩
  | (true,ys,u) =>
    let g := moved h true ys u e
    let row := StreamedRow.row n xs (head g)
    let z := consume n ys row.2.1 (tail g)
    let r := z.val.1
    let q := StreamedRow.take z.val.2.1 (rhs g z)
    ⟨(⟨r.m+1,Fin.cons row.1 r.entries,Fin.snoc r.rhs q.1⟩,
      q.2.1,u+row.2.2+z.val.2.2+q.2.2),by
      have he := finish g z
      obtain ⟨hms,hu⟩ := live h true ys u e
      rw [hms,hu]
      simp only [flag_eq] at he
      exact he⟩
termination_by ms.length
decreasing_by
  have he := (live h true ys u e).1
  rw [he,List.length_cons]
  omega

theorem exact {m : ℕ} (A : Fin m → Vec n) (b : Fin m → ℚ) (tail : Bits)
    (h : Starts n (markers m) (matrix A ++ (rationals b ++ tail))) :
    (consume n (markers m) (matrix A ++ (rationals b ++ tail)) h).val =
      (fields A b,tail,ticks A b) :=
  Option.some.inj ((consume _ _ _ h).property.symm.trans (walk_spec A b tail))

end FlatnessBits.DirectBody
