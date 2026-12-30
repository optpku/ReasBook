/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverTape

namespace FlatnessBits.Driver
open Binary BitRoutine FieldOps FieldOffset
open GraphJoin (concat together)
open AxisVisit (each each_spec)
open AxisProduct (packet skip)
open DescentPacket (wrap framed)
open QueueCount (marks)
open BallSpace BallGain BallBox Central
open UpdateSize (numbering)
open MatrixCommit (copyBits copy_spec)
open VertexQuotient (literal constantQ)
attribute [local irreducible] SharpChoice.choose RowArithmetic.mul RowArithmetic.sub
  RowDigit.add FieldOffset.cell FieldOffset.offset AxisVisit.each BallObjective.oracle
  UpdateCode.writeState

variable {m n : ℕ}

open Rounded (places path)
open UpdateSize (states)
attribute [local irreducible] body candidate

def itemCap (g : ℕ) := 2 * candidate.fuel g + 1
def room (l g : ℕ) := 2 * l + 1 + (2 * (2 * l + 1 + g) + 1) + l * itemCap g

theorem item_size {g : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {S : State (Index n)} (hv : (view A b S).length ≤ g) : (item S.2).length ≤ itemCap g := by
  obtain ⟨p,hp⟩ := candidate.polynomial
  obtain ⟨t,_,hx,ht⟩ := BitRoutine.measured (candidate_ok A b S)
  have he := evalMono p hv
  rw [hp,hp] at he
  rw [item, SystemFrames.frame_length, itemCap]
  omega


variable (h j : ℕ) (acc : Bits)

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (S : State (Index n))
local notation "V" => view A b S

local notation "G" => tape h j acc A b S

theorem tape_size {l g : ℕ} (hj : j ≤ l) (hp : places (dim n) h ≤ l)
    (hv : (V).length ≤ g) (ha : acc.length ≤ l * itemCap g) :
    (G).length ≤ room l g := by
  simp only [tape, focus, List.length_append, SystemFrames.frame_length, marks,
    List.length_replicate, room] at *
  omega

theorem run_path {l g : ℕ} (hj : j ≤ l) (hp : places (dim n) h ≤ l)
    (hv : ∀ T ∈ states h (normalAt A b) (j + 1) S, (view A b T).length ≤ g)
    (ha : acc.length + j * itemCap g ≤ l * itemCap g) :
    ∃ y, RowLoop.Path body (room l g) j G y ∧ y.length ≤ room l g ∧
      body.Emits y (false :: (acc ++ (path h (normalAt A b) j S).flatMap item)) := by
  induction j generalizing acc S with
  | zero =>
    have h₀ := hv S (by simp [states])
    exact ⟨_,RowLoop.zero _ _ _,tape_size h 0 acc A b S hj hp h₀ (by omega),
      by simpa [path] using done h acc A b S⟩
  | succ j ih =>
    rw [states] at hv
    have h₀ := hv S List.mem_cons_self
    have hi := item_size h₀
    rw [Nat.succ_mul] at ha
    obtain ⟨y,hy,hl,hd⟩ := ih (acc ++ item S.2) (afterStep A b S h) (by omega)
      (fun T ht => hv T (List.mem_cons_of_mem _ ht)) (by rw [List.length_append]; omega)
    have hm := RowLoop.one (more h j acc A b S) (tape_size h _ acc A b S hj hp h₀ (by omega))
    refine ⟨y,?_,hl,?_⟩
    · simpa only [Nat.add_comm 1 j] using RowLoop.join hm hy
    · simpa only [path, List.flatMap_cons, List.append_assoc, afterStep] using hd

end FlatnessBits.Driver
