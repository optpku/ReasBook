/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Writeback.Counts

namespace CuttingStockProblem.Cells820.Writeback
variable {m : ℕ} (p : CuttingStockProblem m)

def bound (m : ℕ) := (m+3)*2^m

theorem recover_length (q : Job p) (b : Counts p q) (z : Extras p q)
    (hz : ∀ j, ∑ i, p.width i * z j i ≤ p.stockWidth) :
    (recover p q b z hz).length = q.1.length + q.2 := by
  simp [recover,join]

lemma job_bound {q : Job p} (hq : q ∈ jobs p) : q.1.length + q.2 ≤ bound m := by
  obtain ⟨hl,_,hh⟩ := (mem_jobs p _ _).mp hq
  exact (Nat.add_le_add hl hh).trans_eq (by unfold bound; ring)

/-- All the way from a successful call to the precise recover invocation.
Neither certification nor optimality is needed for this structural fact. -/
def Recovered (q : Job p) (B : ℕ) (t : p.Table) :=
  ∃ (b : Counts p q) (z : Extras p q) (h : Rows p q B b z), t = recover p q b z h.1

variable {q : Job p} {B : ℕ} {t : p.Table}

theorem back_origin {v} (h : back p q B v = some t) : Recovered p q B t := by
  unfold back at h
  dsimp only at h
  split at h
  · rename_i e
    exact ⟨_,_,e,(Option.some.inj h).symm⟩
  · contradiction

theorem parse_origin {out} (h : parse p q B out = some (some t)) : Recovered p q B t := by
  cases out with
  | nil => simp [parse] at h
  | cons a l =>
    cases a with
    | true => cases l <;> simp [parse] at h
    | false =>
      cases e : FlatnessBits.LegacyPolytope.readVector (dim p q) l with
      | none => simp [parse,e] at h
      | some x =>
        obtain ⟨v,l'⟩ := x
        cases l' with
        | cons => simp [parse,e] at h
        | nil =>
          cases f : back p q B v with
          | none => simp [parse,e,f] at h
          | some u =>
            simp [parse,e,f] at h
            subst u
            exact back_origin p f

theorem call_origin {e k} (h : call p q B e = some (some t,k)) : Recovered p q B t := by
  cases he : FlatnessBits.run e.code (payload p q B) (e.fuel (payload p q B).length) with
  | none => simp [call,he] at h
  | some a =>
    obtain ⟨out,r⟩ := a
    cases ha : parse p q B out with
    | none => simp [call,he,ha] at h
    | some ans =>
      simp [call,he,ha] at h
      rw [h.1] at ha
      exact parse_origin p ha

lemma recovered_spec (h : Recovered p q B t) : t.length = q.1.length + q.2 ∧ Good p B t := by
  obtain ⟨b,z,r,rfl⟩ := h
  exact ⟨recover_length ..,recover_spec p q B b z r⟩

theorem call_length {e k} (h : call p q B e = some (some t,k)) :
    t.length = q.1.length + q.2 := (recovered_spec p (call_origin p h)).1

variable (bank : Bank m) {s : Stats}

theorem try_last {l : List (Job p)} (h : tryJobs p bank B l = some (some t,s)) :
    ∃ j ∈ l, ∃ k, call p j B (selectKernel p bank j) = some (some t,k) := by
  induction l generalizing s with
  | nil => simp [tryJobs] at h
  | cons j l ih =>
    cases hc : call p j B (selectKernel p bank j) with
    | none => simp [tryJobs,hc] at h
    | some a =>
      obtain ⟨ans,k⟩ := a
      cases ans with
      | some u =>
        simp [tryJobs,hc] at h
        exact ⟨j,List.mem_cons_self ..,k,h.1 ▸ hc⟩
      | none =>
        cases hh : tryJobs p bank B l with
        | none => simp [tryJobs,hc,hh] at h
        | some a =>
          obtain ⟨ans,r⟩ := a
          simp [tryJobs,hc,hh] at h
          rw [h.1] at hh
          obtain ⟨q,hq,hr⟩ := ih hh
          exact ⟨q,List.mem_cons_of_mem _ hq,hr⟩

theorem try_origin {l : List (Job p)} (h : tryJobs p bank B l = some (some t,s)) :
    ∃ j ∈ l, Recovered p j B t := by
  obtain ⟨j,hj,_,he⟩ := try_last p bank h
  exact ⟨j,hj,call_origin p he⟩

theorem tryJobs_length {l : List (Job p)} (h : tryJobs p bank B l = some (some t,s)) :
    ∃ j ∈ l, t.length = j.1.length + j.2 := by
  obtain ⟨j,hj,hr⟩ := try_origin p bank h
  exact ⟨j,hj,(recovered_spec p hr).1⟩

theorem bisect_last {k lo hi} (h : bisect p bank k lo hi = some (t,s)) :
    ∃ (b : ℕ) (j : Job p), j ∈ jobs p ∧
      ∃ r, call p j b (selectKernel p bank j) = some (some t,r) := by
  induction k generalizing lo hi s with
  | zero =>
    cases e : tryJobs p bank hi (jobs p) with
    | none => simp [bisect,e] at h
    | some a =>
      obtain ⟨ans,r⟩ := a
      cases ans with
      | none => simp [bisect,e] at h
      | some u =>
        simp [bisect,e] at h
        rw [h.1] at e
        exact ⟨hi,try_last p bank e⟩
  | succ k ih =>
    cases e : tryJobs p bank ((lo+hi)/2) (jobs p) with
    | none => simp [bisect,e] at h
    | some a =>
      obtain ⟨ans,r⟩ := a
      cases ans with
      | none =>
        cases hb : bisect p bank k ((lo+hi)/2+1) hi with
        | none => simp [bisect,e,hb] at h
        | some z =>
          obtain ⟨u,v⟩ := z
          simp [bisect,e,hb] at h
          rw [h.1] at hb
          exact ih hb
      | some t' =>
        cases hb : bisect p bank k lo ((lo+hi)/2) with
        | none => simp [bisect,e,hb] at h
        | some z =>
          obtain ⟨u,v⟩ := z
          simp [bisect,e,hb] at h
          rw [h.1] at hb
          exact ih hb

theorem bisect_origin {k lo hi} (h : bisect p bank k lo hi = some (t,s)) :
    ∃ (b : ℕ) (j : Job p), j ∈ jobs p ∧ Recovered p j b t := by
  obtain ⟨b,j,hj,_,he⟩ := bisect_last p bank h
  exact ⟨b,j,hj,call_origin p he⟩

theorem bisect_length {k lo hi} (h : bisect p bank k lo hi = some (t,s)) :
    t.length ≤ bound m := by
  obtain ⟨_,_,hj,hr⟩ := bisect_origin p bank h
  exact (recovered_spec p hr).1.le.trans (job_bound p hj)

theorem solve_length (h : solve p bank = some (t,s)) : t.length ≤ bound m :=
  bisect_length p bank h

end CuttingStockProblem.Cells820.Writeback
