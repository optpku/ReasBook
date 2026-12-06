/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch17.Theorem_17_1_1_AddSubPorts

@[expose] public section

open ANTLocal.Computation
open ANTLocal.Computation.FieldRAM

namespace ANTLocal.Ch17

noncomputable def steps {F : Type*} [Ring F] (code : Program) (s : State F) :
    ℕ → State F
  | 0 => s
  | k + 1 => step code (steps code s k)

private theorem steps_add {F : Type*} [Ring F] (code : Program) (s : State F)
    (a b : ℕ) : steps code s (a + b) = steps code (steps code s a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
      change step code (steps code s (a + b)) =
        step code (steps code (steps code s a) b)
      rw [ih]

def AddSub.bankLoop (op : AddSub) (entry d a b u e : ℕ) : Program :=
  [.branchNatLt d e (entry + 1) (entry + 6),
   match op with | .add => .fieldAdd d a b | .sub => .fieldSub d a b,
   .natAdd d d u, .natAdd a a u, .natAdd b b u,
   .jump entry, .halt]

def AddSub.loaded (op : AddSub) (prelude : Program)
    (entry d a b u e : ℕ) : Program :=
  prelude ++ op.bankLoop entry d a b u e

private theorem AddSub.fetch_branch
    (op : AddSub) (prelude : Program) (entry d a b u e : ℕ)
    (hentry : entry = prelude.length) :
    (op.loaded prelude entry d a b u e)[entry]? =
      some (.branchNatLt d e (entry + 1) (entry + 6)) := by
  subst entry
  simp [AddSub.loaded, AddSub.bankLoop, List.getElem?_append_right]

private theorem AddSub.fetch_arithmetic
    (op : AddSub) (prelude : Program) (entry d a b u e : ℕ)
    (hentry : entry = prelude.length) :
    (op.loaded prelude entry d a b u e)[entry + 1]? =
      some (match op with
        | .add => .fieldAdd d a b
        | .sub => .fieldSub d a b) := by
  subst entry
  cases op <;>
    simp [AddSub.loaded, AddSub.bankLoop, List.getElem?_append_right]

private theorem AddSub.fetch_nat_d
    (op : AddSub) (prelude : Program) (entry d a b u e : ℕ)
    (hentry : entry = prelude.length) :
    (op.loaded prelude entry d a b u e)[entry + 2]? =
      some (.natAdd d d u) := by
  subst entry
  cases op <;>
    simp [AddSub.loaded, AddSub.bankLoop, List.getElem?_append_right,
      Nat.add_assoc]

private theorem AddSub.fetch_nat_a
    (op : AddSub) (prelude : Program) (entry d a b u e : ℕ)
    (hentry : entry = prelude.length) :
    (op.loaded prelude entry d a b u e)[entry + 3]? =
      some (.natAdd a a u) := by
  subst entry
  cases op <;>
    simp [AddSub.loaded, AddSub.bankLoop, List.getElem?_append_right,
      Nat.add_assoc]

private theorem AddSub.fetch_nat_b
    (op : AddSub) (prelude : Program) (entry d a b u e : ℕ)
    (hentry : entry = prelude.length) :
    (op.loaded prelude entry d a b u e)[entry + 4]? =
      some (.natAdd b b u) := by
  subst entry
  cases op <;>
    simp [AddSub.loaded, AddSub.bankLoop, List.getElem?_append_right,
      Nat.add_assoc]

private theorem AddSub.fetch_jump
    (op : AddSub) (prelude : Program) (entry d a b u e : ℕ)
    (hentry : entry = prelude.length) :
    (op.loaded prelude entry d a b u e)[entry + 5]? =
      some (.jump entry) := by
  subst entry
  cases op <;>
    simp [AddSub.loaded, AddSub.bankLoop, List.getElem?_append_right,
      Nat.add_assoc]

private theorem AddSub.fetch_halt
    (op : AddSub) (prelude : Program) (entry d a b u e : ℕ)
    (hentry : entry = prelude.length) :
    (op.loaded prelude entry d a b u e)[entry + 6]? = some .halt := by
  subst entry
  cases op <;>
    simp [AddSub.loaded, AddSub.bankLoop, List.getElem?_append_right,
      Nat.add_assoc]

/-- One complete six-step loop body.  The arithmetic instruction starts from
`{s with pc := entry + 1}`, hence its own `pc` is `entry + 2`.  Subsequent
natural updates read their actual live predecessor states; consequently this
definition and `six_steps` need no register-distinctness hypotheses. -/
def AddSub.body {F : Type*} [Ring F] (op : AddSub)
    (entry d a b u : ℕ) (s : State F) : State F :=
  let s₁ : State F := {s with pc := entry + 1}
  let s₂ := nextField s₁ (s.naturals d)
    (op.value (s.fields (s.naturals a)) (s.fields (s.naturals b)))
    (AddSub.readPorts s a b) 1
  let s₃ := nextNat s₂ d (s.naturals d + s.naturals u)
  let s₄ := nextNat s₃ a (s₃.naturals a + s₃.naturals u)
  let s₅ := nextNat s₄ b (s₄.naturals b + s₄.naturals u)
  {s₅ with pc := entry}

theorem AddSub.six_steps {F : Type*} [Ring F]
    (op : AddSub) (prelude : Program) (entry d a b u e : ℕ) (s : State F)
    (hentry : entry = prelude.length) (hpc : s.pc = entry)
    (hrun : s.status = .running) (hlt : s.naturals d < s.naturals e) :
    steps (op.loaded prelude entry d a b u e) s 6 = op.body entry d a b u s := by
  classical
  let s₁ : State F := {s with pc := entry + 1}
  let s₂ := nextField s₁ (s.naturals d)
    (op.value (s.fields (s.naturals a)) (s.fields (s.naturals b)))
    (AddSub.readPorts s a b) 1
  let s₃ := nextNat s₂ d (s.naturals d + s.naturals u)
  let s₄ := nextNat s₃ a (s₃.naturals a + s₃.naturals u)
  let s₅ := nextNat s₄ b (s₄.naturals b + s₄.naturals u)
  let s₆ : State F := {s₅ with pc := entry}

  have h1 : step (op.loaded prelude entry d a b u e) s = s₁ := by
    simp [step, hpc, hrun, hlt, s₁,
      AddSub.fetch_branch op prelude entry d a b u e hentry]

  have h2 : step (op.loaded prelude entry d a b u e) s₁ = s₂ := by
    have fetch := AddSub.fetch_arithmetic op prelude entry d a b u e hentry
    cases op <;>
      simp [step, hrun, s₁, s₂, AddSub.value, AddSub.readPorts, fetch]

  have h3 : step (op.loaded prelude entry d a b u e) s₂ = s₃ := by
    simp [step, hrun, s₁, s₂, s₃, nextField, touch, Nat.add_assoc,
      AddSub.fetch_nat_d op prelude entry d a b u e hentry]

  have h4 : step (op.loaded prelude entry d a b u e) s₃ = s₄ := by
    simp [step, hrun, s₁, s₂, s₃, s₄, nextField, nextNat, touch,
      Nat.add_assoc,
      AddSub.fetch_nat_a op prelude entry d a b u e hentry]

  have h5 : step (op.loaded prelude entry d a b u e) s₄ = s₅ := by
    simp [step, hrun, s₁, s₂, s₃, s₄, s₅, nextField, nextNat, touch,
      Nat.add_assoc,
      AddSub.fetch_nat_b op prelude entry d a b u e hentry]

  have h6 : step (op.loaded prelude entry d a b u e) s₅ = s₆ := by
    simp [step, hrun, s₁, s₂, s₃, s₄, s₅, s₆, nextField, nextNat, touch,
      Nat.add_assoc,
      AddSub.fetch_jump op prelude entry d a b u e hentry]

  change step (op.loaded prelude entry d a b u e)
    (step (op.loaded prelude entry d a b u e)
    (step (op.loaded prelude entry d a b u e)
    (step (op.loaded prelude entry d a b u e)
    (step (op.loaded prelude entry d a b u e)
    (step (op.loaded prelude entry d a b u e) s))))) = _
  rw [h1, h2, h3, h4, h5, h6]
  rfl

end ANTLocal.Ch17
