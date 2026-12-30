/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LiveGuard

namespace FlatnessBits.LiveEntry
open SystemReader LiftPath DescentResult Polynomial
open DirectEntry (core legal)
variable {k : ℕ}

def continueWith (s : Input) (xs : Bits) (hx : xs = s.encode) : Option (Bits × ℕ) :=
  match h : core s xs hx with
  | none => none
  | some (e,t) => do
    let (a,u) ← LiveGuard.resume e (legal s xs hx h)
    let (ys,w) := WireWriter.witness a
    return (ys,t+u+w)

theorem follows (s : Input) {y : Bits} {t : ℕ}
    (h : DirectEntry.continueWith s s.encode rfl = some (y,t)) :
    ∃ v, continueWith s s.encode rfl = some (y,v) ∧ y.length < v ∧ v ≤ t := by
  rw [DirectEntry.continueWith] at h
  split at h
  · contradiction
  · rename_i e i he
    obtain ⟨⟨a,u⟩,hu,hout⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,hb⟩ := LiveGuard.transfer e (legal s _ rfl he) hu
    obtain ⟨w,hw,hl,_⟩ := QueueWitness.written a
    simp only [WireWriter.witness_eq,hw,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hout
    obtain ⟨rfl,rfl⟩ := hout
    refine ⟨i+v+w,?_,by omega,by omega⟩
    rw [continueWith]
    split
    · rename_i h0; rw [he] at h0; contradiction
    · rename_i b t' h0
      rw [he] at h0
      cases h0
      simp only [hv,Option.bind_eq_bind,Option.bind_some,WireWriter.witness_eq,hw,Option.pure_def]

def run (k : ℕ) (xs : Bits) (h : MarkerHeader.Encoded k xs) : Option (Bits × ℕ) :=
  let z := DirectHeader.systemInput k xs h
  (continueWith z.1 xs (by
    obtain ⟨s,rfl,hs⟩ := h
    simp only [z,DirectHeader.decoded s k hs])).map (fun a ↦ (a.1,z.2+a.2))

theorem refines (s : Input) (hs : s.n ≤ k) {y : Bits} {t : ℕ}
    (he : DirectEntry.run k s.encode ⟨s,rfl,hs⟩ = some (y,t)) :
    ∃ v, run k s.encode ⟨s,rfl,hs⟩ = some (y,v) ∧ y.length < v ∧ v ≤ t := by
  simp only [DirectEntry.run,DirectHeader.decoded s k hs] at he
  cases hc : DirectEntry.continueWith s s.encode rfl with
  | none => rw [hc] at he; contradiction
  | some z =>
    obtain ⟨a,w⟩ := z
    rw [hc] at he
    cases he
    obtain ⟨v,hv,hl,hb⟩ := follows s hc
    refine ⟨MarkerHeader.cost s+v,?_,hl.trans_le (Nat.le_add_left _ _),by dsimp only; omega⟩
    simp only [run,DirectHeader.decoded s k hs,hv,Option.map_some]

theorem certified (k : ℕ) :
    ∃ f : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ a t, run k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ = some (TapeReplay.encode a,t) ∧
      TapeEnd.valid A b a ∧ (TapeReplay.encode a).length < t ∧
      t + (TapeReplay.encode a).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := DirectEntry.certified k
  refine ⟨p,?_⟩
  intro m A b
  obtain ⟨a,t,ht,hv,_,hb⟩ := hp A b
  obtain ⟨v,he,hl,hd⟩ := refines (k := k) ⟨m,k,A,b⟩ le_rfl ht
  refine ⟨a,v,he,hv,hl,?_⟩
  exact (Nat.add_le_add_right hd _).trans hb

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem negative_iff :
    (∃ t, run n (system A b) ⟨⟨m,n,A,b⟩,rfl,le_rfl⟩ = some ([true],t)) ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b) := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨a,t,ht,ha,_⟩ := hp A b
  cases a with
  | none => exact iff_of_true ⟨t,ht⟩ ha
  | some x =>
    have hf : contains_integral_point (rational_matrix_polyhedron A b) :=
      contains_integral_point_iff.mpr ⟨x,ha⟩
    simp [ht,TapeReplay.encode,hf]

theorem witness (hf : contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃! z : Fin n → ℤ, Int.cast ∘ z ∈ rational_matrix_polyhedron A b ∧
      ∃ t, run n (system A b) ⟨⟨m,n,A,b⟩,rfl,le_rfl⟩ = some (false :: vector z,t) := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨a,t,ht,ha,_⟩ := hp A b
  cases a with
  | none => exact ((negative_iff A b).mp ⟨t,ht⟩ hf).elim
  | some x =>
    refine ⟨x,⟨ha,t,ht⟩,?_⟩
    rintro z ⟨_,u,hu⟩
    exact vector_injective (List.cons.inj (Prod.mk.inj (Option.some.inj
      (hu.symm.trans ht))).1).2

end FlatnessBits.LiveEntry

namespace FlatnessBits.LiveEntry
open SystemReader Polynomial DescentResult
open DirectEntry (core legal)
variable {k : ℕ}

theorem core_bound (k : ℕ) :
    ∃ p : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
      ∃ e t, core ⟨m,k,A,b⟩ (system A b) rfl = some (e,t) ∧ sound A b e ∧
        MarkerHeader.cost ⟨m,k,A,b⟩ + t + payload e ≤
          p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := SwapDescent.textbook k
  refine ⟨15*(5*X+C (2*k.size+2))+16*p,?_⟩
  intro m A b
  let s : Input := ⟨m,k,A,b⟩
  obtain ⟨e,t,ht,hs,hb⟩ := hp A b
  obtain ⟨_,hq⟩ := CanonicalInput.encoded
  obtain ⟨u,hu,_⟩ := hq s
  obtain ⟨y,v,hv⟩ := DirectEntry.total s
  obtain ⟨w,hw,hw'⟩ := DirectEntry.transfer s hv
  change SwapDescent.run s.encode = _ at ht
  rw [MarkerEntry.old s hu,hv] at ht
  rw [Option.map_some] at ht
  cases ht
  refine ⟨y,w,hw,hs,?_⟩
  have hc : MarkerHeader.cost s ≤ 15*(5*rational_linear_system_encoding_size A b+2*k.size+2) :=
    (MarkerLimit.input s).trans (Nat.mul_le_mul_left _ (size_bounds A b).2)
  simp only [eval_add,eval_mul,eval_X,eval_C,eval_ofNat]
  unfold s at hc
  dsimp only at hb
  omega

theorem written (s : Input) (hs : s.n ≤ k) {e : Result s.n} {t u : ℕ} {a : TapeEnd.Answer s.n}
    (he : core s s.encode rfl = some (e,t))
    (hu : LiveGuard.resume e (legal s _ rfl he) = some (a,u)) :
    run k s.encode ⟨s,rfl,hs⟩ =
      some ((WireWriter.witness a).1,MarkerHeader.cost s+(t+u+(WireWriter.witness a).2)) := by
  simp only [run,DirectHeader.decoded s k hs]
  rw [continueWith]
  split
  · rename_i h; rw [he] at h; contradiction
  · rename_i e' t' h
    rw [he] at h
    cases h
    rw [hu]
    rfl

theorem direct (k : ℕ) :
    ∃ f : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ a t, run k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ = some (TapeReplay.encode a,t) ∧
      TapeEnd.valid A b a ∧ (TapeReplay.encode a).length < t ∧
      t + (TapeReplay.encode a).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := core_bound k
  obtain ⟨q,hq⟩ := LiveGuard.process k
  let r := p + q.comp p
  refine ⟨r + (SignedVectorWriter.budget.comp (2*r+1) + (2*r+1)),?_⟩
  intro m A b
  let s : Input := ⟨m,k,A,b⟩
  obtain ⟨e,t,ht,hs,hb⟩ := hp A b
  obtain ⟨a,u,hu,ha,hc⟩ := hq A b e hs
  obtain ⟨w,hw,hl,hw'⟩ := QueueWitness.written a
  refine ⟨a,MarkerHeader.cost s+(t+u+w),?_,ha,by omega,?_⟩
  · have h := written s (k:=k) le_rfl ht hu
    rw [WireWriter.witness_eq,hw] at h
    exact h
  · let l := rational_linear_system_encoding_size A b
    have hr : MarkerHeader.cost s+t+(u+TapeEnd.output a) ≤ r.eval l := by
      rw [show r = p + q.comp p from rfl,eval_add,eval_comp]
      exact Nat.add_le_add ((Nat.le_add_right _ _).trans hb)
        (hc.trans (evalMono q ((Nat.le_add_left _ _).trans hb)))
    have he : (TapeReplay.encode a).length ≤ (2*r+1).eval l := by
      rw [QueueWitness.length,eval_add,eval_mul,eval_ofNat,eval_one]
      omega
    have ht' := hw'.trans (evalMono SignedVectorWriter.budget he)
    rw [eval_add,eval_add (p:=SignedVectorWriter.budget.comp (2*r+1)),eval_comp]
    unfold l at *
    omega

end FlatnessBits.LiveEntry
