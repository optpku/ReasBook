/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PathCarry

namespace FlatnessBits.BatchVisit
open Polynomial LiftPath BranchResponse
variable {k : ℕ}

def code : BranchStep.Result k → Sum Bits Bits
  | .found z => .inl (TapeReplay.encode (some z))
  | .next ts => .inr (ResidualStorage.encode ts)

def direction (r : Residual k) (stack : Retained.Raw r) (xs : Bits) : Option (Sum Bits Bits × ℕ) := do
  let (d,tail,u) ← ReadSystem.many CompactSigned.int r.s.n xs
  let v ← TagReader.finish tail
  let (rs,t) ← PathCarry.children r.s d
  let (a,w) ← PathCarry.batch r stack rs
  return (a,u+v+t+w)

theorem same_direction (r : Residual k) (a b : Retained.Raw r) (xs : Bits) :
    direction r a xs = direction r b xs := by
  have e : PathCarry.batch r a = PathCarry.batch r b := funext (PathCarry.batch_same r a b)
  rw [direction,direction,e]

theorem direction_short (r : Residual k) (stack : Retained.Raw r) (xs : Bits) {bs : Bits} {t : ℕ}
    (h : direction r stack xs = some (.inl bs,t)) : bs.length < t := by
  rw [direction] at h
  obtain ⟨⟨d,ys,u⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨rs,i⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z,w,j,_,hj,hs,_⟩ := PathCarry.certified r stack rs
  dsimp only at h
  rw [hj] at h
  cases z with
  | none => cases h
  | some x => cases h;exact (hs x rfl).trans_le (Nat.le_add_left _ _)

def result (rs : BranchTape.Queue k) : Option (Fin k → ℤ) → BranchStep.Result k
  | none => .next rs
  | some z => .found z

theorem routed (k : ℕ) : ∃ p : Polynomial ℕ, ∀ r : Residual k, MarkerResidual.Active r →
    ∀ stack : Retained.Raw r, ∀ d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b),
    ∃ y t, direction r stack (vector d.1) = some (code y,t) ∧ BranchStep.sound r y ∧
      ResidualAnswer.progress r y ∧ t + BranchStep.payload y ≤
        p.eval (r.costSize+(vector d.1).length) := by
  obtain ⟨p,hp⟩ := BranchStep.expansion k
  obtain ⟨q,hq⟩ := BranchStep.certified k
  refine ⟨2*X+2+p+(PathCarry.budget k).comp p+q,?_⟩
  intro r hr stack d
  obtain ⟨rs,t,ht,_,_,hb⟩ := hp r hr.1.1 hr.2 r.path.dimension d
  have hx := ht
  rw [PathCarry.expands] at hx
  obtain ⟨⟨cs,i⟩,hc,eq⟩ := Option.map_eq_some_iff.mp hx
  have he : cs.map (PathJoin.attach r.path) = rs := (Prod.mk.inj eq).1
  have hi : i = t := (Prod.mk.inj eq).2
  subst i
  have hz := PathCarry.certified r stack cs
  dsimp only at hz
  rw [he] at hz
  obtain ⟨z,w,j,hw,hj,_,bj⟩ := hz
  have old : BranchStep.run r d.1 = some (result rs z,t+w) := by
    simp only [BranchStep.run,ht,Option.bind_eq_bind,Option.bind_some,hw]
    cases z <;> rfl
  obtain ⟨y,a,ha,hy,ba⟩ := hq r hr.1.1 hr.2 d
  rw [old] at ha
  cases ha
  obtain ⟨u,hu,bu⟩ := CertificateReader.body d.1
  refine ⟨result rs z,u+2+t+j,?_,hy,?_,?_⟩
  · simp only [direction,CompactSigned.int_eq,hu,Option.bind_eq_bind,Option.bind_some,
      TagReader.end_test,if_true,hc,hj,Option.pure_def]
    cases z <;> rfl
  · intro ts vs hl e
    rw [e] at old
    exact BranchTape.advance hl d old
  · have he : BranchStep.input r d.1 ≤ r.costSize+(vector d.1).length := by
      rw [BranchStep.input,RestoreSize.vector_bits];omega
    have h1 := hb.trans (evalMono _ he)
    have h2 := ba.trans (evalMono _ he)
    have h3 := bj.trans (evalMono _ (show BranchTape.storage rs ≤
        p.eval (r.costSize+(vector d.1).length) by rw [BranchTape.storage];omega))
    simp only [eval_add,eval_comp,eval_mul,eval_ofNat,eval_X]
    omega

end FlatnessBits.BatchVisit

namespace FlatnessBits.BatchVisit
open Polynomial LiftPath BranchResponse
variable {k : ℕ}

def Legal (r : Residual k) (xs : Bits) :=
  ∀ bs t, TagReader.tag xs = some (false,bs,t) → PackedPoint.Valid r bs

theorem valid (r : Residual k) (c : Certificate r) : Legal r (encodeCertificate c) := by
  intro bs t h
  cases c with
  | inl z =>
    change TagReader.tag (false::vector z.1) = _ at h
    rw [TagReader.tag_cons] at h
    cases h
    exact PackedPoint.legal _ _
  | inr d =>
    change TagReader.tag (true::vector d.1) = _ at h
    rw [TagReader.tag_cons] at h
    cases h

def dispatch (r : Residual k) (stack : Retained.Raw r) (xs : Bits) (h : Legal r xs) : Option (Sum Bits Bits × ℕ) :=
  match e : TagReader.tag xs with
  | none => none
  | some (false,bs,t) =>
    let w := PackedPoint.solve r stack bs (h bs t e)
    some (.inl w.1,t+w.2)
  | some (true,bs,t) => (direction r stack bs).map fun y ↦ (y.1,t+y.2)

theorem point (r : Residual k) (stack : Retained.Raw r) (z : Fin r.s.n → ℤ) (h : Legal r (false::vector z)) :
    dispatch r stack (false::vector z) h =
      let w := PackedPoint.solve r stack (vector z) (PackedPoint.legal r z)
      some (.inl w.1,1+w.2) := by
  rw [dispatch]
  split <;> rename_i he <;> rw [TagReader.tag_cons] at he <;> cases he
  rfl

theorem branch (r : Residual k) (stack : Retained.Raw r) (d : Fin r.s.n → ℤ) (h : Legal r (true::vector d)) :
    dispatch r stack (true::vector d) h = (direction r stack (vector d)).map fun y ↦ (y.1,1+y.2) := by
  rw [dispatch]
  split <;> rename_i he <;> rw [TagReader.tag_cons] at he <;> cases he
  rfl

theorem response (k : ℕ) : ∃ p : Polynomial ℕ, ∀ r : Residual k, MarkerResidual.Active r →
    ∀ stack : Retained.Raw r, ∀ c : Certificate r, ∀ h : Legal r (encodeCertificate c),
    ∃ y t, dispatch r stack (encodeCertificate c) h = some (code y,t) ∧ BranchStep.sound r y ∧
      ResidualAnswer.progress r y ∧ t+BranchStep.payload y ≤
        p.eval (r.costSize+(encodeCertificate c).length) := by
  obtain ⟨q,hq⟩ := routed k
  refine ⟨1+PackedPoint.limit k+q,?_⟩
  intro r hr stack c h
  rw [eval_add,eval_add,eval_one]
  cases c with
  | inl z =>
    obtain ⟨t,ht,_,hb⟩ := PackedPoint.certified r stack z.1 (PackedPoint.legal _ _)
    refine ⟨.found (r.path.apply z.1),1+t,?_,⟨z.1,z.2,rfl⟩,?_,?_⟩
    · change dispatch r stack (false::vector z.1) h = _
      rw [point,ht];rfl
    · intro rs ts _ e;cases e
    · change 1+t+EncodingSize.integerVector (r.path.apply z.1) ≤
        1+(PackedPoint.limit k).eval (r.costSize+(false::vector z.1).length)+
        q.eval (r.costSize+(false::vector z.1).length)
      rw [List.length_cons]
      have := hb.trans (evalMono _ (Nat.add_le_add_left (Nat.le_succ _) r.costSize))
      rw [Nat.succ_eq_add_one] at this
      omega
  | inr d =>
    obtain ⟨y,t,ht,hy,hm,hb⟩ := hq r hr stack d
    refine ⟨y,1+t,?_,hy,hm,?_⟩
    · change dispatch r stack (true::vector d.1) h = _
      rw [branch,ht];rfl
    · change 1+t+BranchStep.payload y ≤
        1+(PackedPoint.limit k).eval (r.costSize+(true::vector d.1).length)+
        q.eval (r.costSize+(true::vector d.1).length)
      rw [List.length_cons]
      have := hb.trans (evalMono _ (Nat.add_le_add_left (Nat.le_succ _) r.costSize))
      rw [Nat.succ_eq_add_one] at this
      omega

theorem legal (r : Residual k) (h : MarkerResidual.Active r) {xs : Bits} {t : ℕ}
    (he : HaltResidual.answer r h = some (xs,t)) : Legal r xs := by
  obtain ⟨p,hp⟩ := MarkerResidual.transport k
  obtain ⟨c,u,hu,_⟩ := hp r h
  rw [HaltResidual.answer_eq,hu] at he
  cases he
  exact valid r c

def visit (r : Residual k) (stack : Retained.Raw r) (h : MarkerResidual.Active r) : Option (Sum Bits Bits × ℕ) :=
  match e : HaltResidual.answer r h with
  | none => none
  | some (xs,t) => (dispatch r stack xs (legal r h e)).map fun a ↦ (a.1,t+a.2)

theorem serve (r : Residual k) (stack : Retained.Raw r) (h : MarkerResidual.Active r) (c : Certificate r) (t : ℕ)
    (he : HaltResidual.answer r h = some (encodeCertificate c,t)) :
    visit r stack h = (dispatch r stack (encodeCertificate c) (valid r c)).map fun a ↦ (a.1,t+a.2) := by
  rw [visit]
  split <;> rename_i e <;> rw [he] at e <;> cases e
  rfl

theorem certified (k : ℕ) : ∃ p : Polynomial ℕ, ∀ r : Residual k,
    ∀ stack : Retained.Raw r, ∀ h : MarkerResidual.Active r, ∃ y t,
      visit r stack h = some (code y,t) ∧ BranchStep.sound r y ∧
      ResidualAnswer.progress r y ∧ t+BranchStep.payload y ≤ p.eval r.costSize := by
  obtain ⟨p,hp⟩ := MarkerResidual.transport k
  obtain ⟨q,hq⟩ := response k
  refine ⟨p+q.comp (X+p),?_⟩
  intro r stack h
  obtain ⟨c,t,ht,hl,hb⟩ := hp r h
  obtain ⟨y,u,hu,hy,hm,bu⟩ := hq r h stack c (valid _ _)
  rw [← HaltResidual.answer_eq] at ht
  refine ⟨y,t+u,?_,hy,hm,?_⟩
  · rw [serve r stack h c t ht,hu];rfl
  · rw [eval_add,eval_comp,eval_add,eval_X,Nat.add_assoc]
    exact Nat.add_le_add hb (bu.trans (evalMono q (Nat.add_le_add_left (hl.le.trans hb) _)))

end FlatnessBits.BatchVisit

namespace FlatnessBits.BatchVisit
open LiftPath BranchResponse
variable {k : ℕ}

theorem short (r : Residual k) (stack : Retained.Raw r) (h : MarkerResidual.Active r) {bs : Bits} {t : ℕ}
    (ht : visit r stack h = some (.inl bs,t)) : bs.length < t := by
  obtain ⟨_,hp⟩ := MarkerResidual.transport k
  obtain ⟨c,u,hu,_⟩ := hp r h
  rw [← HaltResidual.answer_eq] at hu
  rw [serve r stack h c u hu] at ht
  obtain ⟨⟨y,v⟩,hy,ht⟩ := Option.map_eq_some_iff.mp ht
  cases ht
  apply lt_of_lt_of_le _ (Nat.le_add_left v u)
  cases c with
  | inl z =>
    change dispatch r stack (false::vector z.1) _ = _ at hy
    obtain ⟨w,hw,hl,_⟩ := PackedPoint.certified r stack z.1 (PackedPoint.legal _ _)
    rw [point,hw] at hy
    cases hy
    exact hl.trans_le (Nat.le_add_left _ _)
  | inr d =>
    change dispatch r stack (true::vector d.1) _ = _ at hy
    rw [branch] at hy
    obtain ⟨⟨a,w⟩,ha,he⟩ := Option.map_eq_some_iff.mp hy
    cases he
    exact (direction_short r stack _ ha).trans_le (Nat.le_add_left _ _)

theorem same (r : Residual k) (a b : Retained.Raw r) (h : MarkerResidual.Active r) :
    visit r a h = visit r b h := by
  obtain ⟨_,hp⟩ := MarkerResidual.transport k
  obtain ⟨c,t,ht,_⟩ := hp r h
  rw [← HaltResidual.answer_eq] at ht
  rw [serve r a h c t ht,serve r b h c t ht]
  cases c with
  | inl z =>
    have eq : encodeCertificate (.inl z : Certificate r) = false::vector z.1 := rfl
    have he : ∀ xs : Bits, xs = false::vector z.1 → ∀ hv : Legal r xs,
        dispatch r a xs hv = dispatch r b xs hv := by
      intro xs hx;subst xs;intro hv
      rw [point,point,PackedPoint.independence r a b]
    rw [he _ eq]
  | inr d =>
    have eq : encodeCertificate (.inr d : Certificate r) = true::vector d.1 := rfl
    have he : ∀ xs : Bits, xs = true::vector d.1 → ∀ hv : Legal r xs,
        dispatch r a xs hv = dispatch r b xs hv := by
      intro xs hx;subst xs;intro hv
      rw [branch,branch,same_direction r a b]
    rw [he _ eq]

end FlatnessBits.BatchVisit
