/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueOutput

/-! Exact suffix behaviour of a queue transition in Exercise 9.10.
Parsing a valid first record consumes the same instruction count with any
unread suffix. Only the writer copies that suffix, at four steps per bit across two scans. -/
namespace FlatnessBits.QueueTransfer
open ReadSystem (Parser many)
open LiftPath BranchTape ResidualStorage

def LocalRead {α : Type} (get : Parser α) (put : α → Bits) : Prop :=
  ∀ a, ∃ t, ∀ tail, get (put a ++ tail) = some (a,tail,t)

theorem array {α : Type} {get : Parser α} {put : α → Bits} (h : LocalRead get put)
    (n : ℕ) : LocalRead (many get n) (fun v ↦ (List.ofFn v).flatMap put) := by
  intro v
  induction n with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → α) = v := Subsingleton.elim _ _
    exact ⟨0,fun tail ↦ by simp [many,e]⟩
  | succ n ih =>
    let w := fun i : Fin n ↦ v i.succ
    obtain ⟨t,ht⟩ := h (v 0)
    obtain ⟨u,hu⟩ := ih w
    have e : Fin.cons (v 0) w = v := Fin.cons_self_tail v
    refine ⟨t+u,?_⟩
    intro tail
    dsimp only
    rw [List.ofFn_succ,List.flatMap_cons,List.append_assoc,many]
    change ((get (put (v 0) ++ ((List.ofFn w).flatMap put ++ tail))).bind _) = _
    rw [ht]
    simp only [Option.bind_eq_bind,Option.bind_some,hu,e]
    rfl

theorem system_read :
    LocalRead (PolyReader.parse ReducedInput.fraction) SystemReader.Input.encode := by
  rintro ⟨m,n,A,b⟩
  have hv (k : ℕ) : LocalRead (many ReducedInput.fraction k) (@rationals k) :=
    array (put := rational) (fun q ↦ ⟨_,ReducedInput.execution q⟩) k
  obtain ⟨t,ht⟩ := array (hv n) m (fun i ↦ A i)
  obtain ⟨u,hu⟩ := hv m b
  refine ⟨3*m.size+2+(3*n.size+2)+t+u,?_⟩
  intro tail
  simp only [SystemReader.Input.encode,system,List.append_assoc,PolyReader.parse,
    ReadDigits.nat_spec,Option.bind_eq_bind,Option.bind_some,ht,hu]
  rfl

theorem path_read (k n : ℕ) :
    LocalRead (ResidualPath.parse k n) ResidualPath.encode := by
  intro p
  induction p with
  | stop =>
    cases k with
    | zero => exact ⟨0,fun _ ↦ rfl⟩
    | succ n => exact ⟨0,fun _ ↦ by simp [ResidualPath.parse,ResidualPath.encode]⟩
  | @step j D o r ih =>
    have h : k ≠ j+1 := Nat.ne_of_lt (Nat.lt_succ_of_le r.dimension)
    have hv (a : ℕ) : LocalRead (many ReadDigits.int a) (@vector a) :=
      array (put := integer) (fun i ↦ ⟨_,ReadDigits.int_spec i⟩) a
    obtain ⟨t,ht⟩ := array (hv j) (j+1) (fun i ↦ D i)
    obtain ⟨u,hu⟩ := hv (j+1) o
    obtain ⟨v,hv'⟩ := ih
    refine ⟨t+u+v,?_⟩
    intro tail
    simp only [ResidualPath.encode,ResidualPath.rows,List.append_assoc,ResidualPath.parse,
      dif_neg h,Option.bind_eq_bind,ht,hu,hv',Option.bind_some]
    rfl

variable {k : ℕ}

theorem read (r : Residual k) :
    ∃ t, t ≤ QueueInput.bound.eval (record r).length ∧
      ∀ tail, QueueInput.parse k (record r ++ tail) = some (r,tail,t) := by
  obtain ⟨x,hx⟩ := system_read r.s
  obtain ⟨y,hy⟩ := path_read _ _ r.path
  let t := x+y+(3*r.ellipsoid.elim 0 List.length+4)
  have ht (tail : Bits) : QueueInput.parse k (record r ++ tail) = some (r,tail,t) := by
    simp only [QueueInput.parse,record,List.append_assoc,hx,Option.bind_eq_bind,
      Option.bind_some,hy,ResidualFrame.exact,Option.pure_def,t]
  obtain ⟨u,hu,bu⟩ := QueueInput.reads r []
  rw [ht] at hu
  have htu := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hu)).2).2
  exact ⟨t,htu.symm ▸ bu,ht⟩

theorem write (ts : Queue k) (tail : Bits) :
    QueueOutput.store ts tail =
      (encode ts ++ tail,QueueOutput.debit ts [] + 4*tail.length) := by
  obtain ⟨t,ht,_⟩ := QueueOutput.certified ts
  simp only [QueueOutput.store,QueueOutput.debit,ht,QueueOutput.pushed,
    show encode ([] : Queue k) = [] from rfl,List.length_nil]
  congr 1
  omega

def transfer (r : Residual k) (ts : Queue k) (tail : Bits) := do
  let (xs,t) := QueueOutput.store (r :: ts) tail
  let (a,ys,u) ← QueueInput.parse k xs
  return (a,ys,t+u)

theorem roundtrip (r : Residual k) (ts : Queue k) :
    ∃ c, c ≤ (QueueOutput.budget k).eval (storage (r :: ts)) +
        QueueInput.bound.eval (record r).length ∧
      ∀ tail, transfer r ts tail = some (r,encode ts ++ tail,c+4*tail.length) := by
  obtain ⟨t,bt,ht⟩ := read r
  have hw := QueueOutput.charge (r :: ts) []
  rw [List.append_nil] at hw
  refine ⟨_,Nat.add_le_add hw bt,?_⟩
  intro tail
  have he : encode (r :: ts) = record r ++ encode ts := rfl
  simp only [transfer,write,he,List.append_assoc,ht,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def,Nat.add_right_comm (QueueOutput.debit (r :: ts) []) _ t]

end FlatnessBits.QueueTransfer
