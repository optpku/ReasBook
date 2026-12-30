/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_30

/-! Enumerate binary lines once per length, then keep exactly those with
the prescribed runs. The columns below are lists of still possible suffixes. -/
namespace Crucipixel.Search
open ExclusionIP
abbrev Strip (n : ℕ) := Fin n → ℤ
abbrev Board (m n : ℕ) := Fin m → Strip n
/-- Store all line domains eagerly. In particular, taking a suffix does
not rerun a chain of previous filters at every column lookup. -/
structure Pools (k l : ℕ) where
  data : Vector (List (Strip l)) k

instance {k l} : CoeFun (Pools k l) (fun _ => Fin k → List (Strip l)) :=
  ⟨fun x => x.data.get⟩
variable {m n : ℕ}

def push {α : Type} (a : α) (v : Fin m → α) : Fin (m+1) → α :=
  Fin.cons (α := fun _ => α) a v

@[simp] lemma push_zero {α : Type} (a : α) (v : Fin m → α) : push a v 0 = a :=
  Fin.cons_zero _ _

@[simp] lemma push_succ {α : Type} (a : α) (v : Fin m → α) (i : Fin m) :
    push a v i.succ = v i := Fin.cons_succ _ _ _

theorem rebuild {α : Type} (v : Fin (m+1) → α) :
    push (v 0) (fun i => v i.succ) = v := by
  funext i; cases i using Fin.cases <;> simp

def lines : (n : ℕ) → List (Strip n)
  | 0 => [0]
  | n+1 =>
    let t := lines n
    t.map (push 0) ++ t.map (push 1)

theorem lines_iff (v : Strip n) : v ∈ lines n ↔ Binary v := by
  induction n with
  | zero =>
    exact iff_of_true (by simp [lines,Subsingleton.elim v 0]) (fun j => Fin.elim0 j)
  | succ n ih =>
    simp only [lines,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (⟨w,h,rfl⟩|⟨w,h,rfl⟩) i <;> cases i using Fin.cases <;> simp [h _]
    · intro h
      have ht : Binary (fun i : Fin n => v i.succ) := fun i => h i.succ
      rcases h 0 with e|e
      · exact .inl ⟨_,ht,by rw [← e]; exact rebuild v⟩
      · exact .inr ⟨_,ht,by rw [← e]; exact rebuild v⟩

def table (f : Fin m → List (Strip n)) : Pools m n := ⟨Vector.ofFn f⟩

@[simp] lemma table_get (f : Fin m → List (Strip n)) (i : Fin m) : table f i = f i := by
  change (Vector.ofFn f).get i = f i
  simp

def later (rs : Pools (m+1) n) : Pools m n := table fun i => rs i.succ

@[simp] lemma later_get (rs : Pools (m+1) n) (i : Fin m) : later rs i = rs i.succ :=
  table_get _ _

def pools (n : ℕ) (clues : Fin m → List ℕ) : Pools m n :=
  let all := lines n
  table fun i => all.filter fun v => line v == clues i

theorem pools_iff (clues : Fin m → List ℕ) (i : Fin m) (v : Strip n) :
    v ∈ pools n clues i ↔ Binary v ∧ line v = clues i := by
  simp [pools,lines_iff]

def col (x : Board m n) (j : Fin n) : Strip m := fun i => x i j

def Fits (rs : Pools m n) (cs : Pools n m) (x : Board m n) :=
  (∀ i, x i ∈ rs i) ∧ ∀ j, col x j ∈ cs j

def advance (cs : Pools n (m+1)) (v : Strip n) : Pools n m :=
  table fun j => ((cs j).filter fun w => w 0 == v j).map fun w i => w i.succ

theorem advance_iff (cs : Pools n (m+1)) (v : Strip n) (j : Fin n) (w : Strip m) :
    w ∈ advance cs v j ↔ push (v j) w ∈ cs j := by
  simp only [advance,table_get,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨u,⟨hu,e⟩,rfl⟩
    rw [← e,rebuild]; exact hu
  · intro h
    exact ⟨_,⟨h,by simp⟩,by simp⟩

theorem fits_push (rs : Pools (m+1) n) (cs : Pools n (m+1)) (v : Strip n) (x : Board m n) :
    Fits rs cs (push v x) ↔ v ∈ rs 0 ∧
      Fits (later rs) (advance cs v) x := by
  have hc (j) : col (push v x) j = push (v j) (col x j) := by
    funext i; cases i using Fin.cases <;> simp [col]
  simp only [Fits,hc,advance_iff]
  rw [Fin.forall_fin_succ]
  simp [and_assoc]

def live (cs : Pools n m) := (List.finRange n).all fun j => !(cs j).isEmpty

theorem live_iff (cs : Pools n m) : live cs = true ↔ ∀ j, cs j ≠ [] := by
  simp [live]

theorem alive {rs : Pools m n} {cs : Pools n m} {x : Board m n} (h : Fits rs cs x) :
    live cs = true :=
  (live_iff cs).mpr fun j => List.ne_nil_of_mem (h.2 j)

end Crucipixel.Search
