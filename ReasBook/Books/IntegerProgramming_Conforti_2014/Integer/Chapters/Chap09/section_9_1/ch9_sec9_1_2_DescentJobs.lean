/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentExit

namespace FlatnessBits.DescentJobs
open BranchSearch Binary LiftPath LayerSlices LayerLedger DescentSplice
open BitRoutine DescentExit Polynomial
variable {m n : ℕ}

def one (f : BitRoutine) := f.tail.seq DescentSplice.machine

def job (c : Cut n) (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (j : ℤ) :=
  frame (saved c.D (c.origin j)) ++ system (c.childA A) (c.childb A b j)

theorem computed {f : BitRoutine} (hf : Implements n f)
    (c : Cut n) (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (j : ℤ)
    {a : Answer n} {t : ℕ}
    (h : CompactDescent.run (c.childA A) (c.childb A b j)
      (system (c.childA A) (c.childb A b j)) = some (a,t)) :
    (one f).Emits (job c A b j) (packet (push c.D (c.origin j) a)) :=
  chain (second _ (hf _ _ a t h)) (pushed _ _ _)

/-- A single control loop over the whole list. Each field runs the same
child code, whether the aggregate list is empty, singleton, or longer. -/
def many (f : BitRoutine) : BitRoutine where
  code := FrameMachine.code true false f.code
  fuel := fun n => n*(2*n+4*f.fuel n+2)+2
  polynomial := by
    obtain ⟨p,hp⟩ := f.polynomial
    exact ⟨X*(2*X+4*p+2)+2,by intro n; simp only [eval_add,eval_mul,eval_X,eval_ofNat,hp]⟩

theorem traverse {α : Type} (get put : α → Bits) (xs : List α) {f : BitRoutine}
    (h : ∀ a ∈ xs, f.Emits (get a) (put a)) :
    (many f).Emits (xs.flatMap (frame ∘ get)) (xs.flatMap put) := by
  obtain ⟨p,hp⟩ := f.polynomial
  let q : Solver := ⟨f.code,p⟩
  have hh : ∀ a : {a // a ∈ xs}, q.Produces (get a.val) (put a.val) :=
    fun a => to_solver p hp (h _ a.property)
  have he := FrameMachine.list_spec false (fun a : {a // a ∈ xs} => get a.val)
    (fun a => put a.val) xs.attach hh
  apply from_solver (p := FrameMachine.listSolver false q) rfl
  · intro n
    simp only [FrameMachine.listSolver,q,many,eval_add,eval_mul,eval_X,eval_ofNat,hp]
  · have eq (g : α → Bits) : xs.attach.flatMap (fun a => g a.val) = xs.flatMap g := by
      rw [← List.flatMap_map (f := Subtype.val),List.attach_map_subtype_val]
    change (FrameMachine.listSolver false q).Produces
      (xs.attach.flatMap (fun a => frame (get a.val))) (xs.attach.flatMap (fun a => put a.val)) at he
    rw [eq (fun x => frame (get x)),eq put] at he
    exact he

def runner (f : BitRoutine) := many (one f)

def jobs (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (d : Fin (n+1) → ℤ) :=
  match Projection.extrema A b d with
  | none => []
  | some (l,u) =>
    let c := makeCut d l u
    (allowed c c.levels).flatMap (frame ∘ job c A b)

end FlatnessBits.DescentJobs
