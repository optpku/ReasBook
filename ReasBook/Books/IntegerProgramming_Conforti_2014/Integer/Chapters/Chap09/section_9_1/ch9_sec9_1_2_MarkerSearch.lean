/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerQueue
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SwapDescent

namespace FlatnessBits.MarkerSearch
open LiftPath BranchTape Polynomial FrontierWeight QueuePolynomial TapeEnd
variable {k : ℕ}

def Prepared : DescentResult.Result k → Prop
  | .pending r => live [r]
  | _ => True

theorem start {m : ℕ} {A : Matrix (Fin m) (Fin k) ℚ} {b : Fin m → ℚ}
    {e : DescentResult.Result k} (h : DescentResult.sound A b e) : Prepared e := by
  cases e with
  | infeasible | found => trivial
  | pending r =>
    change live [r]
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨h.2.2.1.1,h.1⟩

theorem prepared {xs : Bits} {e : DescentResult.Result k} {t : ℕ}
    (h : SwapDescent.run xs = some (⟨k,e⟩,t)) : Prepared e := by
  cases he : SystemReader.decode xs with
  | none =>
    rw [(SwapDescent.malformed _).mpr he] at h
    contradiction
  | some s =>
    rw [(SystemReader.decode_iff _ _).mp he] at h
    obtain ⟨m,n,A,b⟩ := s
    obtain ⟨_,hp⟩ := SwapDescent.textbook n
    obtain ⟨v,j,hv,hs,_⟩ := hp A b
    rw [SystemReader.Input.encode,hv] at h
    cases h
    exact start hs

theorem stored (r : Residual k) :
    WireWriter.store [r] [] = (ResidualStorage.encode [r],QueueOutput.debit [r] []) := by
  have he := QueueOutput.stored [r] []
  rw [List.append_nil,show ResidualStorage.encode ([] : Queue k) = [] from rfl] at he
  rw [WireWriter.store_eq,he]

def initial (r : Residual k) (h : live [r]) : MarkerQueue.Packet k × ℕ :=
  let z := WireWriter.store [r] []
  (⟨z.1,by simp only [z,stored]; exact ⟨_,rfl,h⟩⟩,z.2)

theorem written (r : Residual k) (h : live [r]) :
    initial r h = (MarkerQueue.packet [r] h,QueueOutput.debit [r] []) := by
  simp only [initial,stored]
  rfl

def resume (e : DescentResult.Result k) (h : Prepared e) : Option (TapeEnd.Answer k × ℕ) :=
  match e with
  | .infeasible => some (none,0)
  | .found z => some (some z,0)
  | .pending r => do
    let (clk,d) := QueueDebit.initial k
    let (p,c) := initial r h
    let (a,u) ← MarkerQueue.loop clk p
    return (a,d+c+u)

def run (xs : Bits) : Option (Bits × ℕ) :=
  match he : SwapDescent.run xs with
  | none => none
  | some (⟨_,e⟩,t) => do
    let (a,u) ← resume e (prepared he)
    let (ys,w) := WireWriter.witness a
    return (ys,t+u+w)

theorem continuation {xs : Bits} {e : DescentResult.Result k} {t : ℕ}
    (he : SwapDescent.run xs = some (⟨k,e⟩,t)) {a : TapeEnd.Answer k} {u : ℕ}
    (hu : resume e (prepared he) = some (a,u)) :
    run xs = some ((WireWriter.witness a).1,t+u+(WireWriter.witness a).2) := by
  rw [run]
  split
  · rename_i h
    rw [he] at h
    contradiction
  · rename_i n v j h
    rw [he] at h
    cases h
    rw [hu]
    rfl

theorem process (k : ℕ) :
    ∃ f : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
      (e : DescentResult.Result k), ∀ h : DescentResult.sound A b e,
    ∃ a t, resume e (start h) = some (a,t) ∧ valid A b a ∧
      t + output a ≤ f.eval (DescentResult.payload e) := by
  let w := (QueueLimit.limit k).bits.length
  obtain ⟨p,hp⟩ := MarkerQueue.certified k w
  let extra := C (w+2) + (QueueOutput.budget k).comp (X+1)
  refine ⟨X + (extra + (iter p (weight k)).comp (X+1)),?_⟩
  intro m A b e h
  rw [eval_add,eval_X,eval_add (p := extra),eval_comp (p := iter p (weight k)),eval_add (p := X) (q := 1),eval_X,eval_one]
  cases e with
  | infeasible => exact ⟨none,0,rfl,h,Nat.zero_le _⟩
  | found z =>
    refine ⟨some z,0,rfl,h,?_⟩
    rw [Nat.zero_add]
    exact Nat.le_add_right _ _
  | pending r =>
    have hl : live [r] := by
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact ⟨h.2.2.1.1,h.1⟩
    have hi : total [r] ≤ CounterBits.value (QueueLimit.limit k).bits := by
      rw [CounterBits.bits]
      exact (FrontierWeight.initial r).trans (QueueLimit.enough k)
    obtain ⟨a,u,hu,ha,hb⟩ := hp A b _ [r] le_rfl hl (PendingBranch.start A b h.2.2.1) hi
    let c := QueueOutput.debit [r] []
    refine ⟨a,w+2+c+u,?_,ha,?_⟩
    · simp only [resume,QueueDebit.written,written,hu,Option.bind_eq_bind,
        Option.bind_some,Option.pure_def,w,c]
    · have hle : storage [r] ≤ r.costSize + 1 := by
        rw [cons]
        have : storage ([] : Queue k) = 0 := rfl
        omega
      have hc : w+2+c ≤ extra.eval r.costSize := by
        unfold extra
        rw [eval_add,eval_C,eval_comp,eval_add,eval_one,eval_X]
        have hcost := QueueOutput.charge [r] []
        rw [List.append_nil] at hcost
        exact Nat.add_le_add_left (hcost.trans (evalMono _ hle)) _
      rw [Nat.add_assoc (w+2+c)]
      exact (Nat.add_le_add hc (hb.trans (QueuePolynomial.mono p (FrontierWeight.initial r) hle))).trans
        (Nat.le_add_left _ _)

theorem certified (k : ℕ) :
    ∃ f : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ a t, run (system A b) = some (TapeReplay.encode a,t) ∧ valid A b a ∧
      (TapeReplay.encode a).length < t ∧
      t + (TapeReplay.encode a).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := SwapDescent.textbook k
  obtain ⟨q,hq⟩ := process k
  let r := p + q.comp p
  refine ⟨r + (SignedVectorWriter.budget.comp (2*r+1) + (2*r+1)),?_⟩
  intro m A b
  obtain ⟨e,t,ht,hs,hb⟩ := hp A b
  obtain ⟨a,u,hu,ha,hc⟩ := hq A b e hs
  obtain ⟨w,hw,hl,hw'⟩ := QueueWitness.written a
  refine ⟨a,t+u+w,?_,ha,hl.trans_le (Nat.le_add_left _ _),?_⟩
  · rw [continuation ht hu,WireWriter.witness_eq,hw]
  · let l := rational_linear_system_encoding_size A b
    have hr : t+(u+output a) ≤ r.eval l := by
      rw [show r = p + q.comp p from rfl,eval_add,eval_comp]
      exact Nat.add_le_add ((Nat.le_add_right _ _).trans hb)
        (hc.trans (evalMono q ((Nat.le_add_left _ _).trans hb)))
    have he : (TapeReplay.encode a).length ≤ (2*r+1).eval l := by
      rw [QueueWitness.length,eval_add,eval_mul,eval_ofNat,eval_one]
      omega
    rw [eval_add,eval_add (p := SignedVectorWriter.budget.comp (2*r+1)),eval_comp (p := SignedVectorWriter.budget),Nat.add_assoc (t+u)]
    exact Nat.add_le_add (show t+u ≤ r.eval l by omega)
      (Nat.add_le_add (hw'.trans (evalMono _ he)) he)

theorem malformed (xs : Bits) : run xs = none ↔ SystemReader.decode xs = none := by
  cases h : SystemReader.decode xs with
  | none =>
    have he := (SwapDescent.malformed _).mpr h
    rw [run]
    split
    · simp
    · rename_i hz
      rw [he] at hz
      contradiction
  | some s =>
    have hx := (SystemReader.decode_iff _ _).mp h
    subst xs
    obtain ⟨m,n,A,b⟩ := s
    obtain ⟨_,hp⟩ := certified n
    obtain ⟨a,t,ht,_⟩ := hp A b
    rw [SystemReader.Input.encode,ht]
    simp

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem negative_iff :
    (∃ t, run (system A b) = some ([true],t)) ↔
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
      ∃ t, run (system A b) = some (false :: vector z,t) := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨a,t,ht,ha,_⟩ := hp A b
  cases a with
  | none => exact ((negative_iff A b).mp ⟨t,ht⟩ hf).elim
  | some x =>
    refine ⟨x,⟨ha,t,ht⟩,?_⟩
    rintro z ⟨_,u,hu⟩
    exact vector_injective (List.cons.inj (Prod.mk.inj (Option.some.inj
      (hu.symm.trans ht))).1).2

end FlatnessBits.MarkerSearch
