/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerGateView

namespace FlatnessBits.LayerEngine
open BranchTape LiftPath LayerCells LayerTask LayerPort LayerGateView
variable {k : ℕ} {rs : Queue k} {i j f : ℕ} {bs ys xs : Bits}

def loop (k : ℕ) : ℕ → (xs : Bits) → Allowed k xs → Option (Bits × ℕ)
  | 0, _, _ => none
  | f+1, xs, h =>
    match he : gate xs with
    | none => none
    | some (.inl z, t) => some (z,t)
    | some (.inr x, j) =>
      match hv : visit k x (valid h he) with
      | none => none
      | some (z,u) => (loop k f z (legalNext h he hv)).map fun a ↦ (a.1,j+u+a.2)

theorem exit (h : Allowed k xs) (he : gate xs = some (.inl bs,j)) :
    loop k (f+1) xs h = some (bs,j) := by
  rw [loop]
  split <;> rename_i e <;> rw [he] at e <;> cases e
  rfl

theorem enter (h : Allowed k xs) (he : gate xs = some (.inr ys,j))
    {z : Bits} {u : ℕ} (hv : visit k ys (valid h he) = some (z,u)) :
    loop k (f+1) xs h =
      (loop k f z (legalNext h he hv)).map fun a ↦ (a.1,j+u+a.2) := by
  rw [loop]
  split <;> rename_i e <;> rw [he] at e <;> cases e
  split <;> rename_i g <;> rw [hv] at g <;> cases g
  rfl

theorem packed (r : Residual k) (rs : Queue k) : pack (r :: rs) ≠ [] := by
  intro h
  have e := congrArg List.length h
  rw [LayerCells.length,List.length_nil,List.length_cons] at e
  omega

theorem runRoute (h : Route rs i bs) (f : ℕ) (hf : i ≤ f) :
    ∃ t, loop k (f+1) (true :: pack rs) (queued h) = some (bs,t) := by
  induction h generalizing f with
  | empty => exact ⟨7, exit _ exhausted⟩
  | @point r rs z hr hp =>
    obtain ⟨u,hu⟩ := served hr hp (point (r := r) z (pack rs))
    cases f with
    | zero => omega
    | succ f =>
      rw [enter _ (busy (packed r rs)) hu, exit (xs := TapeReplay.encode (some (r.path.apply z))) _ (closed (vector (r.path.apply z)))]
      exact ⟨_,rfl⟩
  | @leaf r rs vs c bs hr hp hs =>
    obtain ⟨u,hu⟩ := served hr hp (leaf (pack rs) hs)
    obtain ⟨y,rfl⟩ := terminal hs
    cases f with
    | zero => omega
    | succ f =>
      rw [enter _ (busy (packed r rs)) hu, exit _ (closed y)]
      exact ⟨_,rfl⟩
  | @more r rs vs i c bs hr hp hm ht ih =>
    obtain ⟨u,hu⟩ := served hr hp (more rs hm)
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨w,hw⟩ := ih f (by omega)
      rw [enter _ (busy (packed r rs)) hu, hw]
      exact ⟨_,rfl⟩

end FlatnessBits.LayerEngine
