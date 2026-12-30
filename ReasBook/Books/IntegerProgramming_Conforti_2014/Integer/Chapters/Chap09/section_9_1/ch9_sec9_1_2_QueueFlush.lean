/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueBoot
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FramePair

/-! Turn a prefix reader into an ordinary program. Every emitted digit is
tagged, then a delimiter is written and the remaining left stack is copied.
No external concatenation or access to a final configuration is required. -/
namespace FlatnessBits.QueueFlush
open ProgramChain (step stop Steps)
open Binary (frame)

def pc (j : ℕ) := 5 + 2 * j

def cell (j : ℕ) : Instr → ℕ → Instr
  | .emit _ _, 0 => .emit true (pc j + 1)
  | .emit b k, _ => .emit b (pc k)
  | .pop r e z o, _ => .pop r (pc e) (pc z) (pc o)
  | .push r b k, _ => .push r b (pc k)
  | .halt, _ => .emit false 1

def code (p : Program) : Program :=
  [.pop true 5 5 5, .pop false 4 2 3, .emit false 1, .emit true 1, .halt] ++
    List.ofFn fun i : Fin (2 * p.length) ↦
      cell (i.val / 2) (p[i.val / 2]?.getD .halt) (i.val % 2)

private theorem fetch {p : Program} {j : ℕ} {i : Instr} (h : p[j]? = some i)
    (k : ℕ) (hk : k < 2) : (code p)[pc j + k]? = some (cell j i k) := by
  have hj : j < p.length := List.getElem?_eq_some_iff.mp h |>.choose
  have hh : 2 * j + k < 2 * p.length := by omega
  rw [code, pc, Nat.add_assoc]
  simp only [List.cons_append, List.nil_append]
  rw [Nat.add_comm 5]
  simp only [List.getElem?_cons_succ]
  rw [List.getElem?_eq_getElem (by simpa using hh), List.getElem_ofFn]
  simp only [show (2 * j + k) / 2 = j by omega,
    show (2 * j + k) % 2 = k by omega, h, Option.getD_some]

private theorem copy (p : Program) (xs r acc : Bits) :
    execute (code p) (2 * xs.length + 2) ⟨1, xs, r, acc⟩ =
      some (acc.reverse ++ xs, 2 * xs.length + 2) := by
  induction xs generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons b xs ih =>
    have h : Steps (code p) ⟨1, b :: xs, r, acc⟩ ⟨1, xs, r, b :: acc⟩ 2 := by
      refine step (i := .pop false 4 2 3) rfl rfl ?_
      cases b
      · exact step (i := .emit false 1) rfl rfl stop
      · exact step (i := .emit true 1) rfl rfl stop
    have he := h (ih _)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at he
    rw [List.length_cons, Nat.mul_succ]
    exact he

def state (s : Config) (acc : Bits) : Config :=
  ⟨pc s.pc, s.left, s.right, acc⟩

private theorem silent {p : Program} {s q : Config} {i : Instr} (hi : p[s.pc]? = some i)
    (ha : advance s i = some q) (he : ∀ b j, i ≠ .emit b j) (acc : Bits) :
    q.written = s.written ∧ Steps (code p) (state s acc) (state q acc) 1 := by
  cases i with
  | halt => cases ha
  | emit b j => exact (he b j rfl).elim
  | push r b j =>
    cases r <;> simp only [advance, Option.some.injEq] at ha <;> subst q <;>
      exact ⟨rfl, step (fetch hi 0 (by decide)) rfl stop⟩
  | pop r a b c =>
    cases r <;> simp only [advance, Bool.false_eq_true, if_false, if_true, Option.some.injEq] at ha <;>
      subst q <;> refine ⟨rfl, step (fetch hi 0 (by decide)) ?_ stop⟩
    · cases hl : s.left with
      | nil => simp [state, cell, advance, hl]
      | cons d _ => cases d <;> simp [state, cell, advance, hl]
    · cases hr : s.right with
      | nil => simp [state, cell, advance, hr]
      | cons d _ => cases d <;> simp [state, cell, advance, hr]

private theorem simulate {p : Program} {s : Config} {f t : ℕ} {out tail : Bits}
    (h : ReadDigits.trace p f s = some (out, tail, t)) (acc : Bits) :
    ∃ x : Bits, out = s.written.reverse ++ x ∧
      execute (code p) (t + x.length + 2 * tail.length + 2) (state s acc) =
        some (acc.reverse ++ (frame x ++ tail), t + x.length + 2 * tail.length + 2) := by
  induction f generalizing s t out tail acc with
  | zero => cases h
  | succ f ih =>
    cases hi : p[s.pc]? with
    | none => simp [ReadDigits.trace, hi] at h
    | some i =>
      rw [ReadDigits.trace, hi] at h
      cases ha : advance s i with
      | none =>
        cases i with
        | emit => cases ha
        | pop r => cases r <;> cases ha
        | push r => cases r <;> cases ha
        | halt =>
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h) |>.imp_right Prod.mk.inj
          have ht : Steps (code p) (state s acc) ⟨1,s.left,s.right,false :: acc⟩ 1 :=
            step (fetch hi 0 (by decide)) rfl stop
          have hc := ht (copy p _ _ _)
          rw [List.reverse_cons, List.append_assoc, List.singleton_append] at hc
          refine ⟨[], (List.append_nil _).symm, ?_⟩
          rw [List.length_nil, show 1 + 0 + 2 * s.left.length + 2 = 2 * s.left.length + 2 + 1 by omega]
          exact hc
      | some q =>
        simp only [Option.bind_eq_bind, Option.bind_some, ha] at h
        obtain ⟨⟨a,z,u⟩,hu,he⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he) |>.imp_right Prod.mk.inj
        by_cases hw : ∃ b j, i = .emit b j
        · obtain ⟨b,j,rfl⟩ := hw
          simp only [advance, Option.some.injEq] at ha
          subst q
          obtain ⟨x,hx,hc⟩ := ih hu (b :: true :: acc)
          have ht : Steps (code p) (state s acc)
              ⟨pc j,s.left,s.right,b :: true :: acc⟩ 2 :=
            step (fetch hi 0 (by decide)) rfl (step (fetch hi 1 (by decide)) rfl stop)
          have hh := ht hc
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hx hh
          refine ⟨b :: x,hx,?_⟩
          rw [List.length_cons, show u + 1 + (x.length + 1) + 2 * z.length + 2 =
            u + x.length + 2 * z.length + 2 + 2 by omega]
          exact hh
        · push Not at hw
          obtain ⟨hs,ht⟩ := silent hi ha hw acc
          obtain ⟨x,hx,hc⟩ := ih hu acc
          rw [hs] at hx
          refine ⟨x,hx,?_⟩
          rw [show u + 1 + x.length + 2 * z.length + 2 =
            u + x.length + 2 * z.length + 2 + 1 by omega]
          exact ht hc

theorem run_exact {p : Program} {f t : ℕ} {xs out tail : Bits}
    (h : ReadDigits.trace p f ⟨0, xs, [], []⟩ = some (out, tail, t)) :
    run (code p) xs (t + out.length + 2 * tail.length + 3) =
      some (frame out ++ tail, t + out.length + 2 * tail.length + 3) := by
  obtain ⟨x, hx, hc⟩ := simulate h []
  simp only [List.reverse_nil, List.nil_append] at hx hc
  subst x
  have ht : Steps (code p) ⟨0, xs, [], []⟩ (state ⟨0, xs, [], []⟩ []) 1 :=
    step (i := .pop true 5 5 5) rfl rfl stop
  exact ht hc

end FlatnessBits.QueueFlush
