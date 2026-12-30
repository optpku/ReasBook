/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_HaltResidual
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectEntry

/- A physical queue guard. Pop one bit and push it back on a nonempty queue.
   The emitted tag controls dispatch. The trace also returns the restored stack. -/
namespace FlatnessBits.LiveGuard
open MarkerQueue LiftPath BranchTape FrontierWeight
open MarkerResidual (visit)
variable {k : ℕ}

theorem trace (xs : Bits) :
    ReadDigits.trace QueueGuard.code 4 ⟨0,xs,[],[]⟩ =
      some ([xs.isEmpty],xs,if xs = [] then 3 else 4) := by
  cases xs with
  | nil => rfl
  | cons b xs => cases b <;> rfl

theorem execution (xs : Bits) :
    FlatnessBits.run QueueGuard.code xs 4 =
      some ([xs.isEmpty],if xs = [] then 3 else 4) := by
  unfold FlatnessBits.run
  rw [← ReadDigits.projection,trace]
  rfl

theorem peek (xs : Bits) :
    QueueGuard.peek xs = some (xs.isEmpty,xs,if xs = [] then 3 else 4) := by
  rw [QueueGuard.peek, trace]
  rfl

def probe (xs : Bits) : Bool × Bits × ℕ :=
  (QueueGuard.peek xs).get (by rw [peek];rfl)

theorem probe_eq (xs : Bits) :
    probe xs = (xs.isEmpty,xs,if xs = [] then 3 else 4) :=
  Option.get_of_eq_some _ (peek xs)

theorem restored (p : Packet k) {xs : Bits} {t : ℕ}
    (h : probe p.val = (false,xs,t)) : xs = p.val ∧ p.val ≠ [] := by
  rw [probe_eq] at h
  refine ⟨(Prod.mk.inj (Prod.mk.inj h).2).1.symm,?_⟩
  intro eq
  rw [eq] at h
  cases h

def read (p : Packet k) (xs : Bits) (he : xs = p.val) (hn : p.val ≠ []) :=
  DirectPath.read k xs (by rw [he]; exact starts hn)

theorem read_eq (p : Packet k) (xs : Bits) (he : xs = p.val) (hn : p.val ≠ []) :
    read p xs he hn = parse p := by
  subst xs
  rw [parse,dif_neg hn]
  rfl

def perform (p : Packet k) (xs : Bits) (he : xs = p.val) (hn : p.val ≠ []) :
    Option (Action k × ℕ) :=
  match hi : read p xs he hn with
  | none => none
  | some (r,tail,i) =>
    let h := legal p ((read_eq p xs he hn).symm.trans hi)
    match hu : HaltResidual.visit r (active h) with
    | none => none
    | some (.found z,t) => some (.found z,i+t)
    | some (.next ts,t) =>
      let v := WireWriter.store ts tail
      some (.next ⟨v.1,next_live h (by rw [← HaltResidual.visit_eq]; exact hu)⟩,i+t+v.2)

theorem perform_eq (p : Packet k) (xs : Bits) (he : xs = p.val) (hn : p.val ≠ []) :
    perform p xs he hn = MarkerQueue.step p := by
  rw [perform,MarkerQueue.step]
  split
  · rename_i h
    rw [read_eq] at h
    split
    · rfl
    · rename_i e; rw [h] at e; contradiction
  · rename_i r tail i h
    rw [read_eq] at h
    dsimp only
    symm
    split
    · rename_i he'; rw [h] at he'; contradiction
    · rename_i r' tail' i' he'
      rw [h] at he'
      cases he'
      split <;> rename_i hv <;> split <;> rename_i hw <;>
        rw [HaltResidual.visit_eq,hv] at hw <;> cases hw <;> rfl

def tick (p : Packet k) : Option (Option (Action k) × ℕ) :=
  match h : probe p.val with
  | (true,_,t) => some (none,t)
  | (false,xs,t) =>
    let a := restored p h
    (perform p xs a.1 a.2).map fun y ↦ (some y.1,t+y.2)

theorem empty (p : Packet k) (h : p.val = []) : tick p = some (none,3) := by
  have e : probe p.val = (true,[],3) := by rw [h];rfl
  rw [tick]
  split <;> rename_i he <;> rw [e] at he <;> cases he; rfl

theorem busy (p : Packet k) (h : p.val ≠ []) :
    tick p = (MarkerQueue.step p).map fun y ↦ (some y.1,4+y.2) := by
  have e : probe p.val = (false,p.val,4) := by
    rw [probe_eq,if_neg h]
    simp [h]
  rw [tick]
  split
  · rename_i he; rw [e] at he; cases he
  · rename_i xs t he
    have ht : t = 4 := (Prod.mk.inj (Prod.mk.inj (he.symm.trans e)).2).2
    simp only [perform_eq,ht]


/- Weight is used exclusively for termination. No residual list, bound
   or clock is passed to the executable loop. -/
noncomputable def measure (p : Packet k) : ℕ :=
  sInf {w : ℕ | ∃ rs : Queue k, p.val = ResidualStorage.encode rs ∧ w = total rs}

theorem measured (rs : Queue k) (hl : live rs) : measure (packet rs hl) = total rs := by
  have e : {w : ℕ | ∃ ts : Queue k, (packet rs hl).val = ResidualStorage.encode ts ∧ w = total ts}
      = {total rs} := by
    ext w
    constructor
    · rintro ⟨ts,he,rfl⟩
      have eq := ResidualStorage.injective k (show ResidualStorage.encode rs = _ from he)
      subst ts
      rfl
    · intro hw
      exact ⟨rs,rfl,hw⟩
  rw [measure,e,csInf_singleton]

theorem descends {p q : Packet k} {t : ℕ}
    (h : tick p = some (some (.next q),t)) : measure q < measure p := by
  obtain ⟨xs,rs,rfl,hl⟩ := p
  change tick (packet rs hl) = _ at h
  change measure q < measure (packet rs hl)
  rw [measured]
  cases rs with
  | nil => rw [empty _ rfl] at h; cases h
  | cons r rs =>
    have hn : (packet (r::rs) hl).val ≠ [] := ResidualStorage.nonempty r _
    obtain ⟨i,hi,_⟩ := MarkerQueue.head r rs hl
    obtain ⟨_,hp⟩ := MarkerResidual.certified k
    obtain ⟨y,u,hu,_,hg,_⟩ := hp r (hl r List.mem_cons_self)
    rw [busy _ hn,step_eq hl hi hu hg] at h
    cases y with
    | found z => cases h
    | next ts =>
      cases h
      rw [measured]
      exact (hg rs ts hl rfl).2.2

def loop (p : Packet k) : Option (TapeEnd.Answer k × ℕ) :=
  match _ht : tick p with
  | none => none
  | some (none,t) => some (none,t)
  | some (some (.found z),t) => some (some z,t)
  | some (some (.next q),t) => do
    let (a,u) ← loop q
    return (a,t+u)
termination_by measure p
decreasing_by exact descends _ht

theorem done (p : Packet k) (h : p.val = []) : loop p = some (none,3) := by
  rw [loop]
  split <;> rename_i he <;> rw [empty p h] at he <;> cases he; rfl

theorem work (p : Packet k) (h : p.val ≠ []) :
    loop p = (do
      let (act,t) ← MarkerQueue.step p
      match act with
      | .found z => return (some z,4+t)
      | .next q =>
        let (a,u) ← loop q
        return (a,4+t+u)) := by
  rw [loop]
  cases hs : MarkerQueue.step p with
  | none =>
    split <;> rename_i he <;> rw [busy _ h,hs] at he <;> cases he; rfl
  | some z =>
    obtain ⟨a,t⟩ := z
    cases a <;> split <;> rename_i he <;> rw [busy _ h,hs] at he <;> cases he <;> rfl


open TapeEnd
inductive Debits : Bits → List ℕ → Prop
  | stop (xs) : Debits xs []
  | more {xs ys d ds} : QueueDebit.debit xs = some (ys,d) → Debits ys ds → Debits xs (d::ds)

theorem minimum (xs : Bits) (j : ℕ) (h : 0 < CounterBits.value xs) :
    5 ≤ CounterProgram.charge xs j := by
  induction xs generalizing j with
  | nil => cases h
  | cons b xs ih =>
    cases b with
    | true => rw [CounterProgram.charge]; omega
    | false =>
      rw [CounterBits.value] at h
      rw [CounterProgram.charge]
      have := ih (j+1) (by omega)
      omega

theorem costs {xs : Bits} {ds : List ℕ} (h : Debits xs ds) :
    5*ds.length ≤ ds.sum ∧ ds.length ≤ CounterBits.value xs := by
  induction h with
  | stop => simp
  | @more xs ys d ds hd _ ih =>
    have hlt := QueueDebit.decreases hd
    have h := minimum xs 0 (by omega)
    rw [QueueDebit.result,Option.map_eq_some_iff] at hd
    obtain ⟨_,_,he⟩ := hd
    have he' : CounterProgram.charge xs 0 = d := (Prod.mk.inj he).2
    rw [List.sum_cons,List.length_cons]
    omega

def close (a : TapeEnd.Answer k) : ℕ := a.elim 3 (fun _ ↦ 0)

/- Every node actually expanded takes exactly four guard instructions.
   Only a search ending on the empty queue pays three more. The old
   counter debits form a trace, not an estimate of discarded work. -/
theorem account (p : Packet k) (ticks : Bits) {a : TapeEnd.Answer k} {t : ℕ}
    (h : MarkerQueue.loop ticks p = some (a,t)) :
    ∃ v ds, loop p = some (a,v) ∧ Debits ticks ds ∧
      t+4*ds.length+close a = v+ds.sum ∧ ds.length ≤ measure p := by
  by_cases hn : p.val = []
  · rw [MarkerQueue.loop,if_pos hn] at h
    cases h
    exact ⟨3,[],done p hn,.stop _,rfl,Nat.zero_le _⟩
  rw [MarkerQueue.loop,if_neg hn] at h
  split at h
  · contradiction
  · rename_i ys d hd
    obtain ⟨⟨act,c⟩,hs,he⟩ := Option.bind_eq_some_iff.mp h
    rw [work p hn,hs]
    cases act with
    | found z =>
      cases he
      have hm : 0 < measure p := by
        obtain ⟨xs,rs,rfl,hl⟩ := p
        change 0 < measure (packet rs hl)
        rw [measured]
        cases rs with
        | nil => exact (hn rfl).elim
        | cons r rs => exact (positive r.s.n).trans_le (Nat.le_add_right _ _)
      refine ⟨4+c,[d],rfl,.more hd (.stop _),?_,hm⟩
      change d+c+4*1+0 = 4+c+(d+0)
      omega
    | next q =>
      have hm : measure q < measure p := descends (t:=4+c) (by rw [busy p hn,hs];rfl)
      obtain ⟨⟨b,u⟩,hu,hb⟩ := Option.bind_eq_some_iff.mp he
      cases hb
      obtain ⟨v,ds,hv,hds,e,hl⟩ := account q ys hu
      refine ⟨4+c+v,d::ds,?_,.more hd hds,?_,?_⟩
      · simp only [Option.bind_eq_bind,Option.bind_some,hv,Option.pure_def]
      · rw [List.sum_cons,List.length_cons];omega
      · rw [List.length_cons];omega
termination_by measure p
decreasing_by exact hm


theorem complete (p : Packet k) :
    ∃ a t, loop p = some (a,t) ∧ 3 ≤ t := by
  suffices ∀ w : ℕ, ∀ z : Packet k, measure z = w →
      ∃ a t, loop z = some (a,t) ∧ 3 ≤ t from this _ p rfl
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro p hw
    obtain ⟨xs,rs,rfl,hl⟩ := p
    change measure (packet rs hl) = w at hw
    rw [measured] at hw
    change ∃ a t, loop (packet rs hl) = some (a,t) ∧ 3 ≤ t
    cases rs with
    | nil => exact ⟨none,3,done _ rfl,le_rfl⟩
    | cons r rs =>
      have hn : (packet (r::rs) hl).val ≠ [] := ResidualStorage.nonempty r _
      obtain ⟨i,hi,_⟩ := MarkerQueue.head r rs hl
      obtain ⟨_,hp⟩ := MarkerResidual.certified k
      obtain ⟨y,u,hu,_,hg,_⟩ := hp r (hl r List.mem_cons_self)
      rw [work _ hn,step_eq hl hi hu hg]
      cases y with
      | found z => exact ⟨some z,4+(i+u),rfl,by omega⟩
      | next ts =>
        obtain ⟨hl',_,hdrop⟩ := hg rs ts hl rfl
        obtain ⟨a,t,ht,_⟩ := ih _ (hdrop.trans_eq hw) (packet (ts++rs) hl') (measured _ _)
        refine ⟨a,4+(i+u+QueueOutput.debit ts rs)+t,?_,by omega⟩
        simp only [Option.bind_eq_bind,Option.bind_some,ht,Option.pure_def]

theorem saved (p : Packet k) (ticks : Bits) {a : TapeEnd.Answer k} {t : ℕ}
    (h : MarkerQueue.loop ticks p = some (a,t)) :
    ∃ v, loop p = some (a,v) ∧ v ≤ t + close a := by
  obtain ⟨v,ds,hv,hd,e,_⟩ := account p ticks h
  have := (costs hd).1
  exact ⟨v,hv,by omega⟩

theorem setup_cost (k : ℕ) : 3 ≤ (QueueDebit.initial k).2 := by
  have h := (positive k).trans_le (QueueLimit.enough k)
  rw [QueueDebit.written]
  have hn : (QueueLimit.limit k).bits ≠ [] := by
    intro he
    have hc := CounterBits.bits (QueueLimit.limit k)
    rw [he,CounterBits.value] at hc
    omega
  have := List.length_pos_iff.mpr hn
  dsimp
  omega

open MarkerSearch (Prepared initial)

def resume (e : DescentResult.Result k) (h : Prepared e) : Option (TapeEnd.Answer k × ℕ) :=
  match e with
  | .infeasible => some (none,0)
  | .found z => some (some z,0)
  | .pending r => do
    let (p,c) := initial r h
    let (a,u) ← loop p
    return (a,c+u)

theorem transfer (e : DescentResult.Result k) (h : Prepared e) {a : TapeEnd.Answer k} {t : ℕ}
    (he : MarkerSearch.resume e h = some (a,t)) :
    ∃ v, resume e h = some (a,v) ∧ v ≤ t := by
  cases e with
  | infeasible | found => exact ⟨t,he,le_rfl⟩
  | pending r =>
    simp only [MarkerSearch.resume,Option.bind_eq_bind] at he
    obtain ⟨⟨b,u⟩,hu,hb⟩ := Option.bind_eq_some_iff.mp he
    cases hb
    obtain ⟨v,hv,hc⟩ := saved _ _ hu
    have ht : close b ≤ 3 := by cases b <;> simp [close]
    have hs := setup_cost k
    refine ⟨(initial r h).2+v,?_,by omega⟩
    simp only [resume,hv,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

end FlatnessBits.LiveGuard

namespace FlatnessBits.LiveGuard
open LiftPath BranchTape FrontierWeight QueuePolynomial Polynomial
open MarkerQueue (packet step_eq)
open QueueOutput (debit)

/- Bound the executed loop directly. Three steps outside the iterated
   polynomial cover the final empty test, even at weight zero. -/
theorem direct_bound (k : ℕ) :
    ∃ p : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
      (rs : Queue k), ∀ hl : live rs, PendingBranch.Covers A b rs →
    ∃ a t, loop (packet rs hl) = some (a,t) ∧ TapeEnd.valid A b a ∧
      t + TapeEnd.output a ≤ 3 + (iter p (total rs)).eval (storage rs) := by
  obtain ⟨p,hp⟩ := MarkerResidual.certified k
  let g := 4 + MarkerQueue.budget k + p
  let f := g + (QueueOutput.budget k).comp (X+g)
  refine ⟨f,?_⟩
  intro m A b rs hl hc
  induction hw : total rs using Nat.strong_induction_on generalizing rs with
  | h w ih =>
    cases rs with
    | nil =>
      refine ⟨none,3,done _ rfl,PendingBranch.infeasible A b hc,?_⟩
      change 3+0 ≤ 3+_
      omega
    | cons r rs =>
      have hn : (packet (r::rs) hl).val ≠ [] := ResidualStorage.nonempty r _
      obtain ⟨i,hi,hi'⟩ := MarkerQueue.head r rs hl
      obtain ⟨y,u,hu,hy,hprog,hb⟩ := hp r (hl r List.mem_cons_self)
      have hle : r.costSize ≤ storage (r::rs) := by rw [cons];omega
      have cost : 4+i+u+BranchStep.payload y ≤ g.eval (storage (r::rs)) := by
        unfold g
        rw [Nat.add_assoc (4+i),eval_add,eval_add,eval_ofNat]
        exact Nat.add_le_add (Nat.add_le_add_left hi' _) (hb.trans (evalMono p hle))
      rw [work _ hn,step_eq hl hi hu hprog,← hw]
      cases y with
      | found z =>
        refine ⟨some z,4+(i+u),rfl,hc.1 (Set.mem_iUnion₂.mpr ⟨r,List.mem_cons_self,hy⟩),?_⟩
        have h : 0 < total (r::rs) := (positive r.s.n).trans_le (Nat.le_add_right _ _)
        have e := pay f (y:=0) (x:=storage (r::rs))
          (t:=4+i+u+EncodingSize.integerVector z) h (by
            rw [Nat.add_zero]
            unfold f
            rw [eval_add]
            exact (cost.trans (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _))
        rw [base,Nat.add_zero] at e
        change 4+(i+u)+EncodingSize.integerVector z ≤ _
        omega
      | next ts =>
        obtain ⟨hl',hm,hdrop⟩ := hprog rs ts hl rfl
        obtain ⟨hc',_⟩ := BranchProgress.progress A b hm hc
        obtain ⟨a,v,hrun,ha,hv⟩ := ih _ (hdrop.trans_eq hw) (ts++rs) hl' hc' rfl
        let c := debit ts rs
        refine ⟨a,4+(i+u+c)+v,?_,ha,?_⟩
        · simp only [Option.bind_eq_bind,Option.bind_some,hrun,Option.pure_def,c]
        · have hs : 4+i+u+storage (ts++rs) ≤ storage (r::rs)+g.eval (storage (r::rs)) := by
            change 4+i+u+storage ts ≤ _ at cost
            have : storage rs ≤ storage (r::rs) := by rw [cons];omega
            rw [append]
            omega
          have hlen := (Nat.le_add_left _ _).trans hs
          have hc : c ≤ ((QueueOutput.budget k).comp (X+g)).eval (storage (r::rs)) := by
            rw [eval_comp,eval_add,eval_X]
            exact (QueueOutput.charge ts rs).trans (evalMono _ hlen)
          have e := pay f (y:=storage (ts++rs)) (x:=storage (r::rs)) (t:=4+i+u+c)
            hdrop (by unfold f; rw [eval_add];omega)
          omega

end FlatnessBits.LiveGuard

namespace FlatnessBits.LiveGuard
open LiftPath BranchTape FrontierWeight QueuePolynomial Polynomial
open MarkerSearch (start written)

theorem process (k : ℕ) :
    ∃ f : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
      (e : DescentResult.Result k), ∀ h : DescentResult.sound A b e,
    ∃ a t, resume e (start h) = some (a,t) ∧ TapeEnd.valid A b a ∧
      t + TapeEnd.output a ≤ f.eval (DescentResult.payload e) := by
  obtain ⟨p,hp⟩ := direct_bound k
  let f := QueueOutput.budget k + iter p (weight k)
  refine ⟨X+3+f.comp (X+1),?_⟩
  intro m A b e h
  rw [eval_add,eval_add,eval_X,eval_ofNat,eval_comp,eval_add (p:=X) (q:=1),eval_X,eval_one]
  cases e with
  | infeasible => exact ⟨none,0,rfl,h,Nat.zero_le _⟩
  | found z =>
    refine ⟨some z,0,rfl,h,?_⟩
    rw [Nat.zero_add]
    exact (Nat.le_add_right _ 3).trans (Nat.le_add_right _ _)
  | pending r =>
    have hl : live [r] := start h
    obtain ⟨a,u,hu,ha,hb⟩ := hp A b [r] hl (PendingBranch.start A b h.2.2.1)
    let c := QueueOutput.debit [r] []
    refine ⟨a,c+u,?_,ha,?_⟩
    · simp only [resume,written,hu,Option.bind_eq_bind,Option.bind_some,Option.pure_def,c]
    · have hle : storage [r] ≤ r.costSize + 1 := by
        rw [cons]
        have : storage ([] : Queue k) = 0 := rfl
        omega
      have hb' := QueuePolynomial.mono p (FrontierWeight.initial r) hle
      have hc : c ≤ (QueueOutput.budget k).eval (r.costSize+1) := by
        have hcost := QueueOutput.charge [r] []
        rw [List.append_nil] at hcost
        exact hcost.trans (evalMono _ hle)
      change _ ≤ r.costSize + 3 + f.eval (r.costSize+1)
      unfold f
      rw [eval_add]
      omega
end FlatnessBits.LiveGuard
