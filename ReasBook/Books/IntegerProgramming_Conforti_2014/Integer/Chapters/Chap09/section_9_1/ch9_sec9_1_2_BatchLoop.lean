/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BatchVisit

namespace FlatnessBits.BatchLoop
open LiftPath BranchTape FrontierWeight QueuePolynomial Polynomial
open MarkerQueue (Packet packet Head Live active)
open Retained (legal retain saved)
open ResidualStorage (encode)
open LiveGuard (probe probe_eq restored measure measured)
open BatchVisit (visit)
variable {k : ℕ}

def debit (ts rs : Queue k) := 10*(encode ts).length + 4*(encode rs).length + 11

theorem stored (ts rs : Queue k) : WireJoin.push (encode ts) (encode rs) =
    (encode (ts++rs),debit ts rs) := by
  rw [WireJoin.push_eq,QueueOutput.pushed]
  simp [encode,debit]

theorem charged (ts rs : Queue k) : debit ts rs ≤ (QueueOutput.budget k).eval (storage (ts++rs)) :=
  (Nat.le_add_left _ _).trans (QueueOutput.charge ts rs)

theorem next_live {r : Residual k} {tail : Bits} (h : Head r tail) (stack : Retained.Raw r)
    {ts : Bits} {t : ℕ} (hv : visit r stack (active h) = some (.inr ts,t)) :
    Live k (WireJoin.push ts tail).1 := by
  obtain ⟨rs,rfl,hl⟩ := h
  obtain ⟨_,hp⟩ := BatchVisit.certified k
  obtain ⟨y,u,hu,_,hg,_⟩ := hp r stack (hl r List.mem_cons_self)
  rw [hv] at hu
  cases y with
  | found z => cases hu
  | next ts' =>
    cases hu
    rw [stored]
    exact ⟨_,rfl,(hg rs ts' hl rfl).1⟩

inductive Action (k : ℕ) where
  | found (zs : Bits)
  | next (p : Packet k)

def step (p : Packet k) (hn : p.val ≠ []) : Option (Action k × ℕ) :=
  match hi : Retained.read k p.val (MarkerQueue.starts hn) with
  | none => none
  | some (r,ys,tail,i) =>
    let h := legal p (by rw [Retained.parse,dif_neg hn];exact hi : Retained.parse p = some (r,ys,tail,i))
    match hu : visit r (retain h.2) (active h.1) with
    | none => none
    | some (.inl z,t) => some (.found z,i+t)
    | some (.inr ts,t) =>
      let v := WireJoin.push ts tail
      some (.next ⟨v.1,next_live h.1 (retain h.2) hu⟩,i+t+v.2)

theorem step_eq {r : Residual k} {rs : Queue k} (hl : live (r::rs))
    (hn : (packet (r::rs) hl).val ≠ [])
    {i : ℕ} (hi : MarkerQueue.parse (packet (r::rs) hl) = some (r,encode rs,i))
    {y : BranchStep.Result k} {t : ℕ}
    (hu : visit r (saved r (encode rs)) (hl r List.mem_cons_self) = some (BatchVisit.code y,t))
    (hg : ResidualAnswer.progress r y) :
    step (packet (r::rs) hl) hn =
      match y with
      | .found z => some (.found (TapeReplay.encode (some z)),i+t)
      | .next ts => some (.next (packet (ts++rs) (by exact (hg rs ts hl (by rfl)).1)),i+t+debit ts rs) := by
  have hir := Retained.head hl hi
  rw [Retained.parse,dif_neg hn] at hir
  rw [step]
  split
  · rename_i h
    rw [hir] at h
    contradiction
  · rename_i x ys tail j h
    rw [hir] at h
    cases h
    dsimp only
    split
    · rename_i he
      change visit r (saved r (encode rs)) _ = _ at he
      rw [hu] at he
      contradiction
    · rename_i z v he
      change visit r (saved r (encode rs)) _ = _ at he
      rw [hu] at he
      cases y <;> cases he
      rfl
    · rename_i ts v he
      change visit r (saved r (encode rs)) _ = _ at he
      rw [hu] at he
      cases y <;> cases he
      simp only [stored]
      rfl

def perform (p : Packet k) (xs : Bits) (he : xs = p.val) (hn : p.val ≠ []) :
    Option (Action k × ℕ) :=
  step ⟨xs,by rw [he];exact p.property⟩ (by change xs ≠ [];rwa [he])

theorem perform_eq (p : Packet k) (xs : Bits) (he : xs = p.val) (hn : p.val ≠ []) :
    perform p xs he hn = step p hn := by
  subst xs
  rfl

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
    tick p = (step p h).map fun y ↦ (some y.1,4+y.2) := by
  have e : probe p.val = (false,p.val,4) := by
    rw [probe_eq,if_neg h]
    simp [h]
  rw [tick]
  split
  · rename_i he; rw [e] at he; cases he
  · rename_i xs t he
    have ht : t = 4 := (Prod.mk.inj (Prod.mk.inj (he.symm.trans e)).2).2
    simp only [perform_eq,ht]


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
    obtain ⟨_,hp⟩ := BatchVisit.certified k
    obtain ⟨y,u,hu,_,hg,_⟩ := hp r (saved r (encode rs)) (hl r List.mem_cons_self)
    rw [busy _ hn,step_eq hl hn hi hu hg] at h
    cases y with
    | found z => cases h
    | next ts =>
      cases h
      rw [measured]
      exact (hg rs ts hl rfl).2.2

def loop (p : Packet k) : Option (Bits × ℕ) :=
  match _ht : tick p with
  | none => none
  | some (none,t) =>
    let v := RoutineRun.attach [true] []
    some (v.1,t+v.2)
  | some (some (.found z),t) => some (z,t)
  | some (some (.next q),t) => do
    let (a,u) ← loop q
    return (a,t+u)
termination_by measure p
decreasing_by exact descends _ht

theorem done (p : Packet k) (h : p.val = []) : loop p = some ([true],6) := by
  rw [loop]
  split <;> rename_i he <;> rw [empty p h] at he <;> cases he; rw [RoutineRun.attached]; rfl

theorem work (p : Packet k) (h : p.val ≠ []) :
    loop p = (do
      let (act,t) ← step p h
      match act with
      | .found z => return (z,4+t)
      | .next q =>
        let (a,u) ← loop q
        return (a,4+t+u)) := by
  rw [loop]
  cases hs : step p h with
  | none =>
    split <;> rename_i he <;> rw [busy _ h,hs] at he <;> cases he; rfl
  | some z =>
    obtain ⟨a,t⟩ := z
    cases a <;> split <;> rename_i he <;> rw [busy _ h,hs] at he <;> cases he <;> rfl


theorem direct_bound (k : ℕ) :
    ∃ p : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
      (rs : Queue k), ∀ hl : live rs, PendingBranch.Covers A b rs →
    ∃ a t, loop (packet rs hl) = some (TapeReplay.encode a,t) ∧ TapeEnd.valid A b a ∧ (TapeReplay.encode a).length < t ∧
      t + TapeEnd.output a ≤ 6 + (iter p (total rs)).eval (storage rs) := by
  obtain ⟨p,hp⟩ := BatchVisit.certified k
  let g := 4 + MarkerQueue.budget k + p
  let f := g + (QueueOutput.budget k).comp (X+g)
  refine ⟨f,?_⟩
  intro m A b rs hl hc
  induction hw : total rs using Nat.strong_induction_on generalizing rs with
  | h w ih =>
    cases rs with
    | nil =>
      refine ⟨none,6,done _ rfl,PendingBranch.infeasible A b hc,by change 1 < 6; decide,?_⟩
      change 6+0 ≤ 6+_
      omega
    | cons r rs =>
      have hn : (packet (r::rs) hl).val ≠ [] := ResidualStorage.nonempty r _
      obtain ⟨i,hi,hi'⟩ := MarkerQueue.head r rs hl
      obtain ⟨y,u,hu,hy,hprog,hb⟩ := hp r (saved r (encode rs)) (hl r List.mem_cons_self)
      have hle : r.costSize ≤ storage (r::rs) := by rw [cons];omega
      have cost : 4+i+u+BranchStep.payload y ≤ g.eval (storage (r::rs)) := by
        unfold g
        rw [Nat.add_assoc (4+i),eval_add,eval_add,eval_ofNat]
        exact Nat.add_le_add (Nat.add_le_add_left hi' _) (hb.trans (evalMono p hle))
      rw [work _ hn,step_eq hl hn hi hu hprog,← hw]
      cases y with
      | found z =>
        refine ⟨some z,4+(i+u),rfl,hc.1 (Set.mem_iUnion₂.mpr ⟨r,List.mem_cons_self,hy⟩),?_,?_⟩
        · have le := BatchVisit.short r (saved r (encode rs)) _ (bs:=TapeReplay.encode (some z)) hu
          omega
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
        obtain ⟨a,v,hrun,ha,hlv,hv⟩ := ih _ (hdrop.trans_eq hw) (ts++rs) hl' hc' rfl
        let c := debit ts rs
        refine ⟨a,4+(i+u+c)+v,?_,ha,hlv.trans_le (Nat.le_add_left _ _),?_⟩
        · simp only [Option.bind_eq_bind,Option.bind_some,hrun,Option.pure_def,c]
        · have hs : 4+i+u+storage (ts++rs) ≤ storage (r::rs)+g.eval (storage (r::rs)) := by
            change 4+i+u+storage ts ≤ _ at cost
            have : storage rs ≤ storage (r::rs) := by rw [cons];omega
            rw [append]
            omega
          have hlen := (Nat.le_add_left _ _).trans hs
          have hc : c ≤ ((QueueOutput.budget k).comp (X+g)).eval (storage (r::rs)) := by
            rw [eval_comp,eval_add,eval_X]
            exact (charged ts rs).trans (evalMono _ hlen)
          have e := pay f (y:=storage (ts++rs)) (x:=storage (r::rs)) (t:=4+i+u+c)
            hdrop (by unfold f; rw [eval_add];omega)
          omega

end FlatnessBits.BatchLoop
