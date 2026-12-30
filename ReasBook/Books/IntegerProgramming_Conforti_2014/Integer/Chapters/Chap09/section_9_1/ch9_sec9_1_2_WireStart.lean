/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BatchLoop

namespace FlatnessBits.WireStart
open LiftPath BranchTape FrontierWeight QueuePolynomial SystemReader Polynomial
variable {m k : ℕ}

theorem descent (k : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ), ∃ a t,
    DirectInitial.initial A b (system A b) rfl = some (a,t) ∧ GlobalDescent.Reduced A b a ∧
      MarkerHeader.cost ⟨m,k,A,b⟩ + t + storage a.toList ≤
        p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := GlobalDescent.certified k
  refine ⟨15*(5*X+C (2*k.size+2))+432*p+1,?_⟩
  intro m A b
  obtain ⟨a,t,ht,hs,hb⟩ := hp A b
  obtain ⟨i,hi,_,bi⟩ := StackDescent.initial_same k A b _ ht
  obtain ⟨j,hj,_,bj⟩ := SwapDescent.initial_same k A b _ hi
  obtain ⟨u,hu,bu⟩ := DirectInitial.transfer A b hj
  have hc : MarkerHeader.cost ⟨m,k,A,b⟩ ≤ 15*(5*rational_linear_system_encoding_size A b+2*k.size+2) :=
    (MarkerLimit.input _).trans (Nat.mul_le_mul_left _ (size_bounds A b).2)
  have ha : storage a.toList ≤ LiftPath.size a + 1 := by
    cases a with
    | none => exact Nat.zero_le _
    | some r => change storage [r] ≤ r.costSize+1;rw [cons];exact le_rfl
  refine ⟨a,u,hu,hs,?_⟩
  simp only [eval_add,eval_mul,eval_ofNat,eval_X,eval_C,eval_one]
  omega

def Good (k : ℕ) : Sum Bits Bits → Prop
  | .inl _ => True
  | .inr bs => MarkerQueue.Live k bs

def next (k : ℕ) (t : ℕ) (y : Sum Bits Bits) (h : Good k y) : Option (Bits × ℕ) :=
  match y with
  | .inl bs => some (bs,t)
  | .inr bs => (BatchLoop.loop ⟨bs,h⟩).map fun a ↦ (a.1,t+a.2)

theorem covers (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ) (a : Answer k)
    (ha : GlobalDescent.Reduced A b a) :
    PendingBranch.Covers A b a.toList ∧ (∀ r ∈ a.toList,r.ready) ∧ total a.toList ≤ weight k := by
  cases a with
  | none =>
    refine ⟨⟨?_,?_⟩,by simp,Nat.zero_le _⟩
    · simp [FrontierFinish.region]
    · change ¬ contains_integral_point (rational_matrix_polyhedron A b) at ha
      simp [FrontierFinish.region,ha]
  | some r =>
    refine ⟨PendingBranch.start A b ha,?_,FrontierWeight.initial r⟩
    intro v hv
    rw [List.mem_singleton.mp hv]
    exact ha.1

theorem process (k : ℕ) :
    ∃ p : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
    (a : Answer k), GlobalDescent.Reduced A b a →
    ∃ y t, PackedLeaf.batch a.toList = some (y,t) ∧ ∃ h : Good k y, ∃ z u,
      next k t y h = some (TapeReplay.encode z,u) ∧ TapeEnd.valid A b z ∧
      (TapeReplay.encode z).length < u ∧ u ≤ p.eval (storage a.toList) := by
  obtain ⟨q,hq⟩ := BatchLoop.direct_bound k
  refine ⟨PackedLeaf.budget k+(6+iter q (weight k)),?_⟩
  intro m A b a ha
  obtain ⟨hc,hr,hw⟩ := covers A b a ha
  obtain ⟨z,w,t,hz,ht,hl,hb⟩ := PackedLeaf.certified a.toList
  obtain ⟨_,hf⟩ := FrontierFinish.certified k
  obtain ⟨z',i,hi,hs,_⟩ := hf a.toList hr
  rw [hz] at hi
  cases hi
  rw [eval_add,eval_add,eval_ofNat]
  refine ⟨_,t,ht,?_⟩
  cases z with
  | some x =>
    exact ⟨trivial,some x,t,rfl,hc.1 hs,hl x rfl,hb.trans (Nat.le_add_right _ _)⟩
  | none =>
    have hv : live a.toList := fun r h ↦ ⟨hr r h,hs r h⟩
    obtain ⟨z,u,hu,hs',hl',hb'⟩ := hq A b a.toList hv hc
    refine ⟨⟨a.toList,rfl,hv⟩,z,t+u,?_,hs',hl'.trans_le (Nat.le_add_left _ _),?_⟩
    · change (BatchLoop.loop (MarkerQueue.packet a.toList hv)).map _ = _
      rw [hu];rfl
    exact Nat.add_le_add hb ((Nat.le_add_right _ _).trans (hb'.trans
      (Nat.add_le_add_left (QueuePolynomial.mono q hw le_rfl) _)))

end FlatnessBits.WireStart

namespace FlatnessBits.WireStart
open LiftPath BranchTape SystemReader Polynomial
variable {k : ℕ}

theorem legal (s : Input) (xs : Bits) (hx : xs = s.encode) {a : Answer s.n} {t : ℕ}
    (he : DirectInitial.initial s.A s.b xs hx = some (a,t)) :
    GlobalDescent.Reduced s.A s.b a := by
  subst xs
  obtain ⟨_,hp⟩ := descent s.n
  obtain ⟨b,u,hu,hb,_⟩ := hp s.A s.b
  change DirectInitial.initial s.A s.b (system s.A s.b) rfl = some (a,t) at he
  rw [hu] at he
  cases he
  exact hb

theorem valid (s : Input) (a : Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a)
    {y : Sum Bits Bits} {t : ℕ} (he : PackedLeaf.batch a.toList = some (y,t)) : Good s.n y := by
  obtain ⟨_,hp⟩ := process s.n
  obtain ⟨b,u,hu,hb,_⟩ := hp s.A s.b a ha
  rw [hu] at he
  cases he
  exact hb

def resume (s : Input) (a : Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a) : Option (Bits × ℕ) :=
  match he : PackedLeaf.batch a.toList with
  | none => none
  | some (y,t) => next s.n t y (valid s a ha he)

def start (s : Input) (xs : Bits) (h : xs = s.encode) : Option (Bits × ℕ) :=
  match he : DirectInitial.initial s.A s.b xs h with
  | none => none
  | some (a,t) => (resume s a (legal s xs h he)).map fun v ↦ (v.1,t+v.2)

def run (k : ℕ) (xs : Bits) (h : MarkerHeader.Encoded k xs) : Option (Bits × ℕ) :=
  let z := DirectHeader.systemInput k xs h
  (start z.1 xs (by
    obtain ⟨s,rfl,hs⟩ := h
    simp only [z,DirectHeader.decoded s k hs])).map (fun a ↦ (a.1,z.2+a.2))

theorem written (s : Input) (hs : s.n ≤ k) {a : Answer s.n} {t v u : ℕ} {y : Sum Bits Bits}
    {bs : Bits} (he : DirectInitial.initial s.A s.b s.encode rfl = some (a,t))
    (hb : PackedLeaf.batch a.toList = some (y,v)) (h : Good s.n y)
    (hu : next s.n v y h = some (bs,u)) :
    run k s.encode ⟨s,rfl,hs⟩ = some (bs,MarkerHeader.cost s+(t+u)) := by
  simp only [run,DirectHeader.decoded s k hs]
  rw [start]
  split
  · rename_i e;rw [he] at e;contradiction
  · rename_i a' t' e
    rw [he] at e
    cases e
    rw [resume]
    split
    · rename_i g;rw [hb] at g;contradiction
    · rename_i y' v' g
      rw [hb] at g
      cases g
      rw [hu]
      rfl

theorem certified (k : ℕ) :
    ∃ f : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ a t, run k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ = some (TapeReplay.encode a,t) ∧
      TapeEnd.valid A b a ∧ (TapeReplay.encode a).length < t ∧
      t + (TapeReplay.encode a).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := descent k
  obtain ⟨q,hq⟩ := process k
  refine ⟨2*(p+q.comp p),?_⟩
  intro m A b
  let s : Input := ⟨m,k,A,b⟩
  obtain ⟨e,t,ht,hs,hb⟩ := hp A b
  obtain ⟨y,v,hv,h,z,u,hu,ha,hl,hc⟩ := hq A b e hs
  refine ⟨z,MarkerHeader.cost s+(t+u),written s le_rfl ht hv h hu,ha,by omega,?_⟩
  have he := hc.trans (evalMono q ((Nat.le_add_left _ _).trans hb))
  rw [eval_mul,eval_ofNat,eval_add,eval_comp]
  unfold s
  omega

end FlatnessBits.WireStart

namespace FlatnessBits.WireStart
open SystemReader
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

end FlatnessBits.WireStart
