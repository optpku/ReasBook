/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerPort

namespace FlatnessBits.LayerGateView
open BranchTape LiftPath LayerCells LayerTask LayerPort
variable {k : ℕ} {rs : Queue k} {i j : ℕ} {bs ys xs : Bits}

def Allowed (k : ℕ) (xs : Bits) :=
  ∀ ys, xs = true :: ys → ∃ rs : Queue k, ∃ i bs, ys = pack rs ∧ Route rs i bs

theorem queued (h : Route rs i bs) : Allowed k (true :: pack rs) :=
  fun _ he ↦ ⟨rs,i,bs,(List.cons.inj he).2.symm,h⟩

theorem done (ys : Bits) : Allowed k (false :: ys) := by intro _ h; cases h

theorem terminal {c : ℕ} (h : LayerReadout.Scan rs bs c) : ∃ y, bs = false :: y := by
  obtain ⟨i, ⟨_, hb, _⟩, _⟩ := h.2.2.2
  exact ⟨_, hb⟩

theorem safe (h : Route rs i bs) (hn : pack rs ≠ []) :
    ∃ hv : Valid k (pack rs), ∃ z u, visit k (pack rs) hv = some (z,u) ∧ Allowed k z := by
  cases h with
  | empty => exact (hn rfl).elim
  | @point r rs z hr hp =>
    obtain ⟨u,hu⟩ := served hr hp (point (r := r) z (pack rs))
    exact ⟨_,_,_,hu,done _⟩
  | @leaf r rs vs c bs hr hp hs =>
    obtain ⟨u,hu⟩ := served hr hp (leaf (pack rs) hs)
    obtain ⟨_, rfl⟩ := terminal hs
    exact ⟨_,_,_,hu,done _⟩
  | more hr hp hm ht =>
    obtain ⟨u,hu⟩ := served hr hp (more _ hm)
    exact ⟨_,_,_,hu,queued ht⟩

def gate (xs : Bits) : Option (Sum Bits Bits × ℕ) := do
  let (flag,ys,t) ← TagReader.tag xs
  if flag then
    let w := FrameGate.mark true ys
    let (z,u) ← FrameGate.route w.1
    return (z,t+w.2+u)
  else
    let w := RoutineRun.attach [false] ys
    return (.inl w.1,t+w.2)

theorem closed (ys : Bits) : gate (false :: ys) = some (.inl (false :: ys),1+(1+2*ys.length+2)) := by
  simp [gate,TagReader.tag_cons,RoutineRun.attached]

theorem exhausted : gate [true] = some (.inl [true],7) := by
  simp [gate,TagReader.tag_cons,FrameGate.marked,FrameGate.exhausted]

theorem busy (hn : ys ≠ []) : gate (true :: ys) = some (.inr ys,7) := by
  simp [gate,TagReader.tag_cons,FrameGate.marked,FrameGate.busy hn]

theorem openGate (h : Allowed k xs) (he : gate xs = some (.inr ys,j)) :
    ∃ hv : Valid k ys, ∃ z u, visit k ys hv = some (z,u) ∧ Allowed k z := by
  match xs with
  | [] => change none = some _ at he; cases he
  | false :: as => rw [closed] at he; cases he
  | true :: as =>
    by_cases hn : as = []
    · subst as; rw [exhausted] at he; cases he
    rw [busy hn] at he
    cases he
    obtain ⟨qs,i,bs,rfl,ht⟩ := h _ rfl
    exact safe ht hn

theorem valid (h : Allowed k xs) (he : gate xs = some (.inr ys,j)) : Valid k ys :=
  by obtain ⟨hv,_⟩ := openGate h he; exact hv

theorem legalNext (h : Allowed k xs) (he : gate xs = some (.inr ys,j))
    {z : Bits} {u : ℕ} (hv : visit k ys (valid h he) = some (z,u)) :
    Allowed k z := by
  obtain ⟨_,_,_,hw,ha⟩ := openGate h he
  rw [hv] at hw
  cases hw
  exact ha

end FlatnessBits.LayerGateView
