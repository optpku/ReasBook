/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerDispatch

namespace FlatnessBits.LayerFeed
open SystemReader BranchTape
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
variable (d : Fin (n + 1) → ℤ)

def expand :=
  let a := PlainDirection.write ⟨m,n + 1,A,b⟩ d
  pay a.2 (consume A b d a.1)

def project : (s : Input) → (Fin s.n → ℤ) → Job (Queue s.n)
  | ⟨_,0,_,_⟩,_ => none
  | ⟨_,_+1,M,r⟩,z => expand M r z

theorem settled (x : Job (ProjectedLayers.Result n)) (w : ℕ) :
    PlainProject.settle x w = pay w (feed x LayerFrontier.run) := by
  rcases x with _|⟨a,t⟩
  · rfl
  simp only [PlainProject.settle, Option.bind_eq_bind, Option.bind_some, feed, pay_add]
  rcases LayerFrontier.run a with _|⟨ys,u⟩ <;> rfl

theorem input_step :
    let s : Input := ⟨m,n + 1,A,b⟩
    Same (feed (ProjectedLayers.run A b d s.encode) LayerFrontier.run)
      (consume A b d (PlainDirection.write s d).1) := by
  let s : Input := ⟨m,n + 1,A,b⟩
  have hx := all_inputs A b d (PlainDirection.write s d).1
  have he := (PlainDirection.written s d).2.1
  rw [he,PlainProject.same] at hx
  dsimp only
  rw [he]
  exact hx

/-- Joint comparison includes all rejected inputs. The old projection
and the previous writer agree on the downstream time t. The streamed
descent replaces that part by a measured subtotal u. -/
theorem comparison (s : Input) (z : Fin s.n → ℤ) :
    (PathCarry.children s z = none ∧ PlainProject.project s z = none ∧ project s z = none) ∨
    ∃ rs t u, PathCarry.children s z = some (rs,PlainProject.sourceCost s+t) ∧
      PlainProject.project s z = some (rs,(PlainDirection.write s z).2+t) ∧
      project s z = some (rs,(PlainDirection.write s z).2+u) ∧ u ≤ 23*t := by
  obtain ⟨m,_|n,M,r⟩ := s
  · exact .inl ⟨rfl,rfl,rfl⟩
  rw [PathCarry.children, PlainProject.project, project, PlainProject.old_run,
    PlainProject.new_run, settled, settled, expand]
  rcases input_step M r z with ⟨hx,hy⟩ | ⟨rs,t,u,hx,hy,hu⟩
  · rw [hx,hy]
    exact .inl ⟨rfl,rfl,rfl⟩
  rw [hx,hy]
  exact .inr ⟨rs,t,u,rfl,rfl,rfl,hu⟩

theorem limit : ReturnControl.FrontierBound PlainDriver.amp project := by
  intro k s xs z tail i j hd _
  rcases comparison s z with ⟨ha,_,hb⟩ | ⟨rs,t,u,ha,_,hb,hu⟩
  · exact .inl ⟨hb,ha⟩
  have hi := PlainDirection.read_cost hd
  have hj := (PlainDirection.written s z).2.2.2.2
  have hl := PlainProject.paid s
  refine .inr ⟨rs,_,_,hb,ha,?_⟩
  unfold PlainDriver.amp
  omega

abbrev driver : ReturnControl.Driver :=
  { PlainDriver.compiled with frontier := some ⟨project, limit⟩ }

theorem active (s : Input) (z : Fin s.n → ℤ) :
    @ReturnControl.expand driver s z = project s z := rfl

end FlatnessBits.LayerFeed
