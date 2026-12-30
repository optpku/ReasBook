/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerPrefix
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerResidual
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WireWriter
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ResidualQueue
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectPath

namespace FlatnessBits.MarkerQueue
open ResidualStorage (encode nonempty)
open QueueOutput (debit stored)
open LiftPath BranchTape Polynomial FrontierWeight QueuePolynomial
open MarkerResidual (Active visit)
variable {k : ℕ}

def Live (k : ℕ) (xs : Bits) : Prop := ∃ rs : Queue k, xs = encode rs ∧ live rs
abbrev Packet (k : ℕ) := {xs : Bits // Live k xs}
def packet (rs : Queue k) (h : live rs) : Packet k := ⟨encode rs,rs,rfl,h⟩


theorem starts {p : Packet k} (hn : p.1 ≠ []) : MarkerPrefix.Starts k p.1 := by
  obtain ⟨xs,rs,rfl,hl⟩ := p
  cases rs with
  | nil => exact (hn rfl).elim
  | cons r rs => exact MarkerPrefix.starts r (encode rs)

def parse (p : Packet k) : Option (Residual k × Bits × ℕ) :=
  if h : p.1 = [] then none else DirectPath.read k p.1 (starts h)

noncomputable def budget (k : ℕ) : Polynomial ℕ :=
  15*(C (ResidualStorage.factor k)*X)

theorem head (r : Residual k) (rs : Queue k) (hl : live (r::rs)) :
    ∃ t, parse (packet (r::rs) hl) = some (r,encode rs,t) ∧
      t ≤ (budget k).eval (storage (r::rs)) := by
  obtain ⟨t,ht,hb⟩ := DirectPath.reads r (encode rs)
  refine ⟨t,?_,hb.trans ?_⟩
  · have hn : (packet (r::rs) hl).1 ≠ [] := nonempty r (encode rs)
    rw [parse,dif_neg hn]
    exact ht _
  · simp only [budget,eval_mul,eval_C,eval_X,eval_ofNat]
    refine Nat.mul_le_mul_left _ ((ResidualStorage.record_length r).trans
      (Nat.mul_le_mul_left _ ?_))
    rw [cons]
    omega

def Head (r : Residual k) (tail : Bits) := ∃ rs : Queue k, tail = encode rs ∧ live (r::rs)

theorem legal (p : Packet k) {r : Residual k} {tail : Bits} {i : ℕ}
    (hi : parse p = some (r,tail,i)) : Head r tail := by
  obtain ⟨xs,rs,rfl,hl⟩ := p
  cases rs with
  | nil =>
    rw [parse] at hi
    split at hi
    · contradiction
    · rename_i hn
      exact (hn rfl).elim
  | cons x rs =>
    obtain ⟨j,hj,_⟩ := head x rs hl
    change parse (packet (x::rs) hl) = _ at hi
    rw [hj] at hi
    cases hi
    exact ⟨rs,rfl,hl⟩

theorem active {r : Residual k} {tail : Bits} (h : Head r tail) : Active r := by
  obtain ⟨rs,_,hl⟩ := h
  exact hl r List.mem_cons_self

theorem next_live {r : Residual k} {tail : Bits} (h : Head r tail)
    {ts : Queue k} {t : ℕ} (hv : visit r (active h) = some (.next ts,t)) :
    Live k (WireWriter.store ts tail).1 := by
  obtain ⟨rs,rfl,hl⟩ := h
  obtain ⟨_,hp⟩ := MarkerResidual.certified k
  obtain ⟨y,u,hu,_,hg,_⟩ := hp r (hl r List.mem_cons_self)
  rw [hv] at hu
  cases hu
  rw [WireWriter.store_eq,stored]
  exact ⟨_,rfl,(hg rs ts hl rfl).1⟩

inductive Action (k : ℕ) where
  | found (z : Fin k → ℤ)
  | next (p : Packet k)

def step (p : Packet k) : Option (Action k × ℕ) :=
  match hi : parse p with
  | none => none
  | some (r,tail,i) =>
    match hu : visit r (active (legal p hi)) with
    | none => none
    | some (.found z,t) => some (.found z,i+t)
    | some (.next ts,t) =>
      let v := WireWriter.store ts tail
      some (.next ⟨v.1,next_live (legal p hi) hu⟩,i+t+v.2)

theorem step_eq {r : Residual k} {rs : Queue k} (hl : live (r::rs))
    {i : ℕ} (hi : parse (packet (r::rs) hl) = some (r,encode rs,i))
    {y : BranchStep.Result k} {t : ℕ}
    (hu : visit r (hl r List.mem_cons_self) = some (y,t))
    (hg : ResidualAnswer.progress r y) :
    step (packet (r::rs) hl) =
      match y with
      | .found z => some (.found z,i+t)
      | .next ts => some (.next (packet (ts++rs) (by exact (hg rs ts hl (by rfl)).1)),i+t+debit ts rs) := by
  rw [step]
  split
  · rename_i h
    rw [hi] at h
    contradiction
  · rename_i x tail j h
    rw [hi] at h
    cases h
    split
    · rename_i he
      rw [hu] at he
      contradiction
    · rename_i z v he
      rw [hu] at he
      cases he
      rfl
    · rename_i ts v he
      rw [hu] at he
      cases he
      simp only [WireWriter.store_eq,stored]
      rfl

def loop (ticks : Bits) (p : Packet k) : Option (TapeEnd.Answer k × ℕ) :=
  if p.1 = [] then some (none,0)
  else
    match _hd : QueueDebit.debit ticks with
    | none => none
    | some (ys,d) => do
      let (act,t) ← step p
      match act with
      | .found z => return (some z,d+t)
      | .next q =>
        let (a,u) ← loop ys q
        return (a,d+t+u)
termination_by CounterBits.value ticks
decreasing_by exact QueueDebit.decreases _hd

theorem unfold_step {ticks ys : Bits} {d : ℕ}
    (hd : QueueDebit.debit ticks = some (ys,d)) {r : Residual k} {rs : Queue k}
    (hl : live (r::rs)) :
    loop ticks (packet (r::rs) hl) = (do
      let (act,t) ← step (packet (r::rs) hl)
      match act with
      | .found z => return (some z,d+t)
      | .next q =>
        let (a,u) ← loop ys q
        return (a,d+t+u)) := by
  have hn : (packet (r::rs) hl).1 ≠ [] := nonempty r (encode rs)
  rw [loop,if_neg hn]
  split
  · rename_i he
    rw [hd] at he
    contradiction
  · rename_i bs v he
    rw [hd] at he
    cases he
    rfl

theorem certified (k : ℕ) (w : ℕ) :
    ∃ p : Polynomial ℕ,
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
      (ticks : Bits) (rs : Queue k), ticks.length ≤ w → ∀ hl : live rs,
      PendingBranch.Covers A b rs → total rs ≤ CounterBits.value ticks →
    ∃ a t, loop ticks (packet rs hl) = some (a, t) ∧ TapeEnd.valid A b a ∧
      t + TapeEnd.output a ≤ (iter p (total rs)).eval (storage rs) := by
  obtain ⟨p, hp⟩ := MarkerResidual.certified k
  obtain ⟨q, hq⟩ := QueueDebit.certified
  let g := C (q.eval w) + budget k + p
  let f := g + (QueueOutput.budget k).comp (X + g)
  refine ⟨f, ?_⟩
  intro m A b ticks rs
  induction hj : CounterBits.value ticks generalizing ticks rs with
  | zero =>
    intro _ hl hc ht
    cases rs with
    | nil => exact ⟨none, 0, by rw [loop,if_pos (show (packet ([] : Queue k) hl).1 = [] from rfl)], PendingBranch.infeasible A b hc, Nat.zero_le _⟩
    | cons r rs =>
      have h : 0 < total (r :: rs) := (positive r.s.n).trans_le (Nat.le_add_right _ _)
      omega
  | succ j ih =>
    intro hw hl hc hj'
    cases rs with
    | nil => exact ⟨none, 0, by rw [loop,if_pos (show (packet ([] : Queue k) hl).1 = [] from rfl)], PendingBranch.infeasible A b hc, Nat.zero_le _⟩
    | cons r rs =>
      obtain ⟨bs, d, hd, hv, hlen, hcost⟩ := hq ticks (by omega)
      have hr := hl r List.mem_cons_self
      obtain ⟨y, u, hu, hy, hprog, hb⟩ := hp r hr
      have hle : r.costSize ≤ storage (r :: rs) := by rw [cons]; omega
      obtain ⟨i,hi,hi'⟩ := head r rs hl
      have cost : d + i + u + BranchStep.payload y ≤ g.eval (storage (r :: rs)) := by
        unfold g
        rw [Nat.add_assoc (d+i),eval_add,eval_add,eval_C]
        exact Nat.add_le_add (Nat.add_le_add (hcost.trans (evalMono q hw)) hi')
          (hb.trans (evalMono p hle))
      rw [unfold_step hd hl,step_eq hl hi hu hprog]
      cases y with
      | found z =>
        refine ⟨some z, d + i + u, by rw [Nat.add_assoc]; rfl, hc.1 (Set.mem_iUnion₂.mpr
          ⟨r, List.mem_cons_self, hy⟩), ?_⟩
        have h : 0 < total (r :: rs) := (positive r.s.n).trans_le (Nat.le_add_right _ _)
        have e := pay f (y := 0) (x := storage (r :: rs))
          (t := d + i + u + EncodingSize.integerVector z) h
          (by
              rw [Nat.add_zero]
              unfold f
              rw [eval_add]
              exact (cost.trans (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _))
        rw [base, Nat.add_zero] at e
        exact e
      | next ts =>
        obtain ⟨hl', hm, hdrop⟩ := hprog rs ts hl rfl
        obtain ⟨hc', _⟩ := BranchProgress.progress A b hm hc
        obtain ⟨a, v, hrun, ha, hv'⟩ := ih bs (ts ++ rs) (by omega)
          (hlen.le.trans hw) hl' hc' (by omega)
        let c := debit ts rs
        refine ⟨a,d+i+u+c+v,?_,ha,?_⟩
        · simp only [Option.bind_eq_bind,Option.bind_some,hrun,Option.pure_def]
          rw [Nat.add_assoc d i u, Nat.add_assoc d (i+u) c]
        · have hstep : d + i + u + storage (ts ++ rs) ≤
              storage (r :: rs) + g.eval (storage (r :: rs)) := by
            change d + i + u + storage ts ≤ _ at cost
            have : storage rs ≤ storage (r :: rs) := by rw [cons]; omega
            rw [append]
            omega
          have hlen := (Nat.le_add_left _ _).trans hstep
          have hc : c ≤ ((QueueOutput.budget k).comp (X + g)).eval (storage (r :: rs)) := by
            rw [eval_comp,eval_add,eval_X]
            exact (QueueOutput.charge ts rs).trans (evalMono _ hlen)
          rw [Nat.add_assoc (d+i+u+c)]
          refine (Nat.add_le_add_left hv' _).trans (pay f hdrop ?_)
          unfold f
          rw [eval_add]
          omega

end FlatnessBits.MarkerQueue
