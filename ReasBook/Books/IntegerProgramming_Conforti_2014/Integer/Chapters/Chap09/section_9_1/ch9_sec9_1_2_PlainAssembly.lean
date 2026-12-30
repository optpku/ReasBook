/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PlainRows

namespace FlatnessBits.PlainTape
open BranchTape ChildStream
open ChildBatch (assembled)
open ChildPacket (cells)
open QueueFields (Output)
variable {d : ℕ}

theorem minimum (rs : Queue d) :
    4*rs.length ≤ (ResidualStorage.encode rs).length := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    simp only [ResidualStorage.encode, List.flatMap_cons, List.length_append, List.length_cons,
      ResidualStorage.record, ResidualFrame.length, SystemFrames.encode, natural_length] at ih ⊢
    omega

theorem sizes (p : Bits) (rs : Queue d) :
    let l := (assembled p rs).length
    let v := (word p (cells rs)).length
    let u := cost p (cells rs)
    l = (ResidualStorage.encode rs).length + rs.length*p.length ∧
    v + 2*(rs.length*p.length) = 2*l+2*rs.length+2*p.length+1 ∧
    u = 3*l+4*(rs.length*p.length)+5*rs.length+3*p.length+3 := by
  have h := count p (cells rs)
  have n : (cells rs).length = rs.length := by simp [cells]
  simp only [n, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm p.length rs.length] at h
  refine ⟨ChildPacket.growth p rs, ?_, ?_⟩
  · simp only [word, List.length_append, SystemFrames.frame_length, assembled]
    omega
  · simp only [cost, assembled]
    omega

theorem ready (p : Output) (rs : Queue d) :
    TotalRun.Halts code (prepare p rs).1 := by
  rw [(prepared p rs).1]
  exact ⟨_,_,_,execution _ _⟩

/-- No computed fuel and no second copy of the parent supplied by
the caller. All repetitions of the parent happen inside ChildStream. -/
def assemble (p : Output) (rs : Queue d) : Output :=
  let a := prepare p rs
  let b := TotalRun.run code a.1 (ready p rs)
  (b.1, a.2+b.2)

theorem assembled_ok (p : Output) (rs : Queue d) :
    assemble p rs = (assembled p.1 rs, (prepare p rs).2+cost p.1 (cells rs)) := by
  have he : run code (prepare p rs).1 (cost p.1 (cells rs)) =
      some (assembled p.1 rs,cost p.1 (cells rs)) := by
    rw [(prepared p rs).1]
    exact execution _ _
  simp only [assemble, TotalRun.agrees _ he]

/-- The length of the assembled queue already counts every emitted
copy of the same path. Keep that term in both identities until the
last inequality, including when the child queue is empty. -/
theorem linear (p : Output) (rs : Queue d) (hn : rs = [] → p.1 = [])
    (ht : p.2 ≤ 2 * p.1.length + 1) :
    let l := (assembled p.1 rs).length
    let v := (prepare p rs).1.length
    let w := (assemble p rs).2
    2*v ≤ 5*l+2 ∧ p.2+5*v+3+3*l+3 ≤ w ∧ w ≤ 32*l+17 := by
  have hp : p.1.length ≤ rs.length*p.1.length := by
    cases rs with
    | nil => simp [hn rfl]
    | cons a rs => rw [List.length_cons, Nat.succ_mul]; omega
  obtain ⟨ha,hv,hc⟩ := sizes p.1 rs
  have hm := minimum rs
  obtain ⟨ho,_,h₁,h₂⟩ := prepared p rs
  dsimp only
  rw [assembled_ok, ho]
  dsimp only
  omega

theorem attached {k : ℕ} (p : LiftPath.Path d k) (rs : Queue d) (t : ℕ) :
    (assemble (ResidualPath.encode p,t) rs).1 =
      ResidualStorage.encode (rs.map (PathJoin.attach p)) := by
  rw [assembled_ok]
  exact ChildPacket.attached p rs

end FlatnessBits.PlainTape
