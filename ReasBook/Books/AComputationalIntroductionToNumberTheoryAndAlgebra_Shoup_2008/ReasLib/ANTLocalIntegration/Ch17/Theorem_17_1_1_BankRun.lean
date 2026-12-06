/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch17.Theorem_17_1_1_AddSubLoop

@[expose] public section

open ANTLocal.Computation
open ANTLocal.Computation.FieldRAM

namespace ANTLocal.Ch17

private theorem bank_steps_add {F : Type*} [Ring F] (code : Program) (s : State F)
    (a b : ℕ) : steps code s (a + b) = steps code (steps code s a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
      change step code (steps code s (a + b)) =
        step code (steps code (steps code s a) b)
      rw [ih]

private theorem bank_body_fieldSpace {F : Type*} [Ring F]
    (op : AddSub) (entry d a b u : ℕ) (s : State F) :
    (op.body entry d a b u s).fieldSpace =
      max (max (max s.fieldSpace (s.naturals d + 1))
        (s.naturals a + 1)) (s.naturals b + 1) := by
  cases op <;>
    simp [AddSub.body, nextField, nextNat, touch, AddSub.readPorts]

private structure BankInv {F : Type*} [Ring F] (op : AddSub)
    (s₀ : State F) (entry D A B d a b u e n : ℕ) (k : ℕ)
    (t : State F) : Prop where
  pc : t.pc = entry
  running : t.status = .running
  nd : t.naturals d = D + k
  na : t.naturals a = A + k
  nb : t.naturals b = B + k
  nu : t.naturals u = 1
  ne : t.naturals e = D + n
  ops : t.fieldOps = s₀.fieldOps + k
  output : ∀ j < k, t.fields (D + j) =
    op.value (s₀.fields (A + j)) (s₀.fields (B + j))
  other : ∀ j, (∀ q < k, j ≠ D + q) → t.fields j = s₀.fields j
  naturals : ∀ r, r ≠ d → r ≠ a → r ≠ b → t.naturals r = s₀.naturals r
  space : t.fieldSpace ≤
    max (max (max (D + n) (A + n)) (B + n)) s₀.fieldSpace

private theorem AddSub.bankLoop_invariant {F : Type*} [Ring F]
    (op : AddSub) (prelude : Program) (entry d a b u e D A B n : ℕ)
    (s₀ : State F) (hentry : entry = prelude.length)
    (hpc : s₀.pc = entry) (hrun : s₀.status = .running)
    (hd : s₀.naturals d = D) (ha : s₀.naturals a = A)
    (hb : s₀.naturals b = B) (hu : s₀.naturals u = 1)
    (he : s₀.naturals e = D + n)
    (hda : d ≠ a) (hdb : d ≠ b) (hab : a ≠ b)
    (hud : u ≠ d) (hua : u ≠ a) (hub : u ≠ b)
    (hed : e ≠ d) (hea : e ≠ a) (heb : e ≠ b)
    (hDA : ∀ i < n, ∀ j < n, D + i ≠ A + j)
    (hDB : ∀ i < n, ∀ j < n, D + i ≠ B + j) :
    ∀ k ≤ n, BankInv op s₀ entry D A B d a b u e n k
      (steps (op.loaded prelude entry d a b u e) s₀ (6 * k)) := by
  classical
  intro k
  induction k with
  | zero =>
      intro _
      exact ⟨hpc, hrun, by simpa [steps] using hd,
        by simpa [steps] using ha, by simpa [steps] using hb,
        by simpa [steps] using hu, by simpa [steps] using he,
        by simp [steps], by simp [steps], by simp [steps],
        by simp [steps], by simp [steps]⟩
  | succ k ih =>
      intro hkn
      have hk : k ≤ n := by omega
      have hkn' : k < n := by omega
      let t := steps (op.loaded prelude entry d a b u e) s₀ (6 * k)
      have p : BankInv op s₀ entry D A B d a b u e n k t := ih hk
      have hlt : t.naturals d < t.naturals e := by
        rw [p.nd, p.ne]
        omega
      have hsix := AddSub.six_steps op prelude entry d a b u e t hentry
        p.pc p.running hlt
      have hs : steps (op.loaded prelude entry d a b u e) s₀ (6 * (k + 1)) =
          op.body entry d a b u t := by
        rw [Nat.mul_succ, bank_steps_add]
        exact hsix
      have hAo : t.fields (A + k) = s₀.fields (A + k) :=
        p.other _ (fun q hq h => hDA q (by omega) k hkn' h.symm)
      have hBo : t.fields (B + k) = s₀.fields (B + k) :=
        p.other _ (fun q hq h => hDB q (by omega) k hkn' h.symm)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs]
        simp [AddSub.body]
      · rw [hs]
        simpa [AddSub.body, nextField, nextNat, touch] using p.running
      · rw [hs]
        simp [AddSub.body, nextField, nextNat, touch, Function.update,
          p.nd, p.nu, hda, hdb, Nat.add_assoc]
      · rw [hs]
        simp [AddSub.body, nextField, nextNat, touch, Function.update,
          p.na, p.nu, hab, hda.symm, hud, Nat.add_assoc]
      · rw [hs]
        simp [AddSub.body, nextField, nextNat, touch, Function.update,
          p.nb, p.nu, hdb.symm, hab.symm, hud, hua, hda.symm, Nat.add_assoc]
      · rw [hs]
        simp [AddSub.body, nextField, nextNat, touch, Function.update,
          p.nu, hud, hua, hub, hda.symm, hdb.symm, hab.symm]
      · rw [hs]
        simp [AddSub.body, nextField, nextNat, touch, Function.update,
          p.ne, hed, hea, heb, hda.symm, hdb.symm, hab.symm, hud, hua]
      · rw [hs]
        simp [AddSub.body, nextField, nextNat, touch, p.ops, Nat.add_assoc]
      · intro j hj
        by_cases hjk : j = k
        · subst j
          rw [hs]
          simp [AddSub.body, nextField, nextNat, touch,
            p.nd, p.na, p.nb, hAo, hBo]
        · have hjk' : j < k := by omega
          have hne : D + j ≠ D + k := by omega
          rw [hs]
          simpa [AddSub.body, nextField, nextNat, touch, Function.update,
            p.nd, hne, hjk] using p.output j hjk'
      · intro j hj
        have hne : j ≠ D + k := hj k (by omega)
        rw [hs]
        simp [AddSub.body, nextField, nextNat, touch, Function.update,
          p.nd, hne]
        exact p.other j (fun q hq => hj q (by omega))
      · intro r hrd hra hrb
        rw [hs]
        simp [AddSub.body, nextField, nextNat, touch, Function.update,
          hrd, hra, hrb, p.naturals r hrd hra hrb]
      · rw [hs, bank_body_fieldSpace, p.nd, p.na, p.nb]
        have hspace := p.space
        omega

theorem AddSub.bankLoop_correct {F : Type*} [Ring F]
    (op : AddSub) (prelude : Program) (entry d a b u e D A B n : ℕ)
    (s₀ : State F) (hentry : entry = prelude.length)
    (hpc : s₀.pc = entry) (hrun : s₀.status = .running)
    (hd : s₀.naturals d = D) (ha : s₀.naturals a = A)
    (hb : s₀.naturals b = B) (hu : s₀.naturals u = 1)
    (he : s₀.naturals e = D + n)
    (hda : d ≠ a) (hdb : d ≠ b) (hab : a ≠ b)
    (hud : u ≠ d) (hua : u ≠ a) (hub : u ≠ b)
    (hed : e ≠ d) (hea : e ≠ a) (heb : e ≠ b)
    (hDA : ∀ i < n, ∀ j < n, D + i ≠ A + j)
    (hDB : ∀ i < n, ∀ j < n, D + i ≠ B + j) :
    let r := steps (op.loaded prelude entry d a b u e) s₀ (6 * n + 2)
    r.status = .done ∧ r.pc = entry + 6 ∧ r.fieldOps = s₀.fieldOps + n ∧
    (∀ j < n, r.fields (D + j) =
      op.value (s₀.fields (A + j)) (s₀.fields (B + j))) ∧
    (∀ j < n, r.fields (A + j) = s₀.fields (A + j)) ∧
    (∀ j < n, r.fields (B + j) = s₀.fields (B + j)) ∧
    (∀ j, (∀ q < n, j ≠ D + q) → r.fields j = s₀.fields j) ∧
    (∀ q, q ≠ d → q ≠ a → q ≠ b → r.naturals q = s₀.naturals q) ∧
    r.fieldSpace ≤
      max (max (max (D + n) (A + n)) (B + n))
        (max s₀.fieldSpace (r.naturals 1)) := by
  classical
  let code := op.loaded prelude entry d a b u e
  let t := steps code s₀ (6 * n)
  have p : BankInv op s₀ entry D A B d a b u e n n t :=
    AddSub.bankLoop_invariant op prelude entry d a b u e D A B n s₀ hentry
      hpc hrun hd ha hb hu he hda hdb hab hud hua hub hed hea heb hDA hDB
      n le_rfl
  have hnot : ¬t.naturals d < t.naturals e := by
    rw [p.nd, p.ne]
    exact Nat.lt_irrefl _
  have hbranch : step code t = {t with pc := entry + 6} := by
    simp [code, step, AddSub.loaded, AddSub.bankLoop, hentry, p.pc,
      p.running, hnot, List.getElem?_append_right]
  have hhalt : step code ({ t with pc := entry + 6 } : State F) =
      ({ t with pc := entry + 6, status := .done, fieldSpace := max t.fieldSpace (t.naturals 1) } : State F) := by
    simp [code, step, AddSub.loaded, AddSub.bankLoop, hentry, p.running,
      List.getElem?_append_right]
  have hfin : steps code s₀ (6 * n + 2) =
      step code (step code t) := rfl
  have hf : (steps code s₀ (6 * n + 2)).fields = t.fields := by
    rw [hfin, hbranch, hhalt]
  have hn : (steps code s₀ (6 * n + 2)).naturals = t.naturals := by
    rw [hfin, hbranch, hhalt]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfin, hbranch, hhalt]
  · rw [hfin, hbranch, hhalt]
  · rw [hfin, hbranch, hhalt]
    exact p.ops
  · intro j hj
    rw [hf]
    exact p.output j hj
  · intro j hj
    rw [hf]
    exact p.other _ (fun q hq h => hDA q hq j hj h.symm)
  · intro j hj
    rw [hf]
    exact p.other _ (fun q hq h => hDB q hq j hj h.symm)
  · intro j hj
    rw [hf]
    exact p.other j hj
  · intro q hqd hqa hqb
    rw [hn]
    exact p.naturals q hqd hqa hqb
  · rw [hfin, hbranch, hhalt]
    change max t.fieldSpace (t.naturals 1) ≤
      max (max (max (D + n) (A + n)) (B + n))
        (max s₀.fieldSpace (t.naturals 1))
    exact max_le (p.space.trans (max_le_max le_rfl (le_max_left _ _)))
      ((le_max_right _ _).trans (le_max_right _ _))

end ANTLocal.Ch17
