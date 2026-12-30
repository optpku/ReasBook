/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_GlobalDescent

/-! Follow the actual fixed-row substitutions. Each recorded intermediate word
is emitted, parsed, and used in the next run. Both directions of the handoff
are charged. This measures the bit subroutines, excluding host control. -/
namespace FlatnessBits.PlaneTrace
open LiftPath FixedDescent
variable {m n : ℕ}

structure Link where
  word : Bits
  write : ℕ
  read : ℕ

def volume (xs : List Link) := (xs.map fun x ↦ x.word.length + 1 + x.read).sum

inductive Chain {m : ℕ} : {n : ℕ} → Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) →
    Residual n → ℕ → List Link → Prop
  | stop {n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
      {y : Option Bits} {t : ℕ}
      (h : CompactDescent.run A b (system A b) =
        some (some ⟨⟨m, n, A, b⟩, y, .stop⟩, t)) :
      Chain A b ⟨⟨m, n, A, b⟩, y, .stop⟩ t []
  | step {n : ℕ} {A : Matrix (Fin m) (Fin (n+1)) ℚ} {b : Fin m → ℚ} {i : Fin m}
      {M : Matrix (Fin m) (Fin n) ℚ} {v : Fin m → ℚ} {r : Residual n}
      {d : Fin (n+1) → ℤ} {l : ℚ} {j : ℤ} {c : BranchSearch.Cut n} {z : Fin (n+1) → ℤ}
      {p q e w u k t : ℕ} {xs : List Link}
      (inspect : RowClassification.inspect A b (system A b) = some (.fixed i, p))
      (select : MeasuredSelection.run n (A i) (system A b) = some ((d, l, some j), q))
      (move : RowTransform.translation d l j = some ((c, z), e))
      (form : ChildArithmetic.fromOrigin c A b z = some ((M, v), w))
      (emit : EmitSystem.run ⟨m, n, M, v⟩ = some (system M v, u))
      (parse : ChildTape.read m n (system M v) = some ((M, v), k))
      (child : CompactDescent.run M v (system M v) = some (some r, t))
      (rest : Chain M v r t xs) :
      Chain A b (r.push c.D z) (p + (q + e + w + u + (k + t))) (⟨system M v,u,k⟩ :: xs)

def charges (xs : List Link) := (xs.map fun x ↦ x.write + x.read).sum

theorem fees {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {r : Residual n}
    {t : ℕ} {xs : List Link} (h : Chain A b r t xs) :
    volume xs ≤ charges xs ∧ charges xs ≤ t := by
  induction h with
  | stop _ => simp [volume, charges]
  | step _ _ _ _ he _ _ _ ih =>
    have hu := ChildTape.emitted _ _ he
    simp only [volume, charges, List.map_cons, List.sum_cons] at *
    omega

theorem execution {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {r : Residual n}
    {t : ℕ} {xs : List Link} (h : Chain A b r t xs) :
    CompactDescent.run A b (system A b) = some (some r, t) := by
  cases h with
  | stop he => exact he
  | step hi hq hz hw hf hk hv _ =>
    rw [CompactDescent.run, CompactDescent.advance, hi]
    simp only [Option.bind_eq_bind, Option.bind_some, CompactDescent.after,
      descend, hq, hz, hw, hf, ChildTape.call, hk, hv, Option.pure_def, push, Option.map_some]

theorem accounting {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {r : Residual n}
    {t : ℕ} {xs : List Link} (h : Chain A b r t xs) :
    r.s.m = m ∧ xs.length + r.s.n = n ∧ volume xs ≤ t := by
  refine ⟨?_, ?_, (fees h).1.trans (fees h).2⟩
  · induction h with
    | stop _ => rfl
    | step _ _ _ _ _ _ _ _ ih => exact ih
  · induction h with
    | stop _ => exact Nat.zero_add _
    | step _ _ _ _ _ _ _ _ ih =>
      simp only [List.length_cons, Residual.push]
      omega

theorem trace (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {r : Residual n} {t : ℕ}
    (h : CompactDescent.run A b (system A b) = some (some r, t)) :
    ∃ xs, Chain A b r t xs := by
  induction n generalizing b t with
  | zero =>
    have he := h
    rw [CompactDescent.run, CompactDescent.leaf] at he
    obtain ⟨⟨ok,v⟩, _, hx⟩ := Option.bind_eq_some_iff.mp he
    cases ok
    · cases hx
    · have hr := Option.some.inj (Prod.mk.inj (Option.some.inj hx)).1
      subst r
      exact ⟨[], .stop h⟩
  | succ n ih =>
    have he := h
    rw [CompactDescent.run, CompactDescent.advance] at he
    obtain ⟨⟨k,p⟩, hi, hx⟩ := Option.bind_eq_some_iff.mp he
    change CompactDescent.after CompactDescent.run A b (system A b) k p = _ at hx
    cases k with
    | empty | unbounded => cases hx
    | full =>
      rw [CompactDescent.after] at hx
      obtain ⟨⟨y,_,u⟩, _, hy⟩ := Option.bind_eq_some_iff.mp hx
      have hr := Option.some.inj (Prod.mk.inj (Option.some.inj hy)).1
      subst r
      exact ⟨[], .stop h⟩
    | fixed i =>
      rw [CompactDescent.after] at hx
      obtain ⟨⟨a,u⟩, ha, hu⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hu)
      unfold descend at ha
      obtain ⟨⟨⟨d,l,layer⟩,q⟩, hq, hb⟩ := Option.bind_eq_some_iff.mp ha
      cases layer with
      | none => cases hb
      | some j =>
        obtain ⟨⟨⟨c,z⟩,e⟩, hz, hc⟩ := Option.bind_eq_some_iff.mp hb
        obtain ⟨⟨⟨M,v⟩,w⟩, hw, hd⟩ := Option.bind_eq_some_iff.mp hc
        obtain ⟨⟨ys,f⟩, hf, hg⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨f',hf',_⟩ := EmitSystem.linear ⟨m,n,M,v⟩
        have heq : ys = system M v := (Prod.mk.inj (Option.some.inj (hf.symm.trans hf'))).1
        subst ys
        obtain ⟨⟨a',g⟩, hj, hk⟩ := Option.bind_eq_some_iff.mp hg
        obtain ⟨k,hk',_⟩ := ChildTape.measured M v
        unfold ChildTape.call at hj
        rw [hk'] at hj
        simp only [Option.bind_eq_bind, Option.bind_some] at hj
        obtain ⟨⟨a'',g'⟩, hv, hh⟩ := Option.bind_eq_some_iff.mp hj
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hh)
        obtain ⟨hs, rfl⟩ := Prod.mk.inj (Option.some.inj hk)
        obtain ⟨s,ha',rfl⟩ := Option.map_eq_some_iff.mp hs
        change a'' = some s at ha'
        subst a''
        obtain ⟨xs,hr⟩ := ih M v hv
        exact ⟨_, .step hi hq hz hw hf hk' hv hr⟩

theorem replay (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {r : Residual n} {t : ℕ}
    (h : CompactDescent.run A b (system A b) = some (some r, t))
    (z : Fin r.s.n → ℤ) :
    ∃ xs w, Chain A b r t xs ∧ volume xs ≤ t ∧
      r.path.replay z = some w ∧ w.point = r.path.apply z ∧ w.trace.length = xs.length := by
  obtain ⟨xs,hx⟩ := trace A b h
  obtain ⟨_,hl,hv⟩ := accounting hx
  obtain ⟨w, hw, hp, _, _, ht⟩ := r.path.exact z
  exact ⟨xs,w,hx,hv,hw,hp,by omega⟩

open Polynomial BranchSearch Binary

/-- The forward traffic is already covered by the descent charge. Only
the reverse substitutions need to be added for a supplied residual point.
The size of that point is included explicitly in the polynomial argument. -/
theorem boxed (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {r : Residual n} {t : ℕ},
    GlobalDescent.boxed n (system A b) 0 = some (some r,t) →
    ∀ z ∈ points r.s.A r.s.b,
    let B := BoxReduction.matrix A
    let v := BoxReduction.boundedRhs A b
    ∃ xs d u w, CanonicalInput.decode (system B v) = some (⟨_,n,B,v⟩,d) ∧
      Chain B v r u xs ∧ (system B v).length + 1 + d + volume xs ≤ t ∧
      r.path.replay z = some w ∧ w.point ∈ points A b ∧
      w.trace.length = xs.length ∧
      t + w.ticks ≤ p.eval (rational_linear_system_encoding_size A b +
        EncodingSize.integerVector z) := by
  obtain ⟨q,hq⟩ := GlobalDescent.boxed_bound n
  refine ⟨q + (pathPolynomial n).comp (q + X), ?_⟩
  intro m A b r t h z hz B v
  obtain ⟨a,t',ha,hr,ht⟩ := hq A b 0
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans h))
  obtain ⟨f,d,u,hf,hd,hu,he⟩ := GlobalDescent.boxed_trace A b h
  obtain ⟨xs,hx⟩ := trace B v hu
  obtain ⟨_,hl,hv⟩ := accounting hx
  have hb : (system B v).length < f := by simpa using (cost_bounds hf).2.2
  obtain ⟨w,hw,hp,hw',hc⟩ := r.path.measured z
  have hi : w.point ∈ r.image := ⟨z,hz,hp.symm⟩
  refine ⟨xs,d,u,w,hd,hx,by omega,hw,hr.2.1 hi,by omega,?_⟩
  rw [eval_add, eval_comp, eval_add, eval_X]
  change t' + r.costSize ≤ 0 + _ at ht
  rw [zero_add, Residual.costSize] at ht
  have hm := evalMono q (Nat.le_add_right (rational_linear_system_encoding_size A b)
    (EncodingSize.integerVector z))
  exact Nat.add_le_add (by omega) (hc.trans (evalMono _ (by omega)))

end FlatnessBits.PlaneTrace
