/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordEllipsoid
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrintedUniform
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SignedVectorWriter
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectionBits

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WireWriter
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowDigits

/-! Row-major encoding of a change matrix. The signed digit readers
consume precisely the written fields, leaving the suffix intact. The
host still reconstructs integers and prepares fixed-width words. -/
namespace FlatnessBits.MatrixWrite
open Conforti96 Polynomial RestoreSize QueueBuild SignedVectorWriter
variable {n : ℕ}

def enc (V : Change n) := (List.ofFn (fun i ↦ V i)).flatMap vector


def decode (n : ℕ) (xs : Bits) : Option (Change n × Bits × ℕ) := do
  let (v,t,c) ← ReadSystem.many (ReadSystem.many RowDigits.signed n) n xs
  return (Matrix.of v,t,c)

theorem decode_spec (V : Change n) (tail : Bits) :
    ∃ c, decode n (enc V ++ tail) = some (V,tail,c) ∧ c ≤ 2*(enc V).length := by
  obtain ⟨c,hc,hb⟩ := ReadSystem.many_spec (ResidualPath.integers n) n (fun i ↦ V i) tail
  refine ⟨c,?_,hb⟩
  rw [decode,RowDigits.signed_eq,enc,hc]
  rfl

def read (n : ℕ) (xs : Bits) := (decode n xs).map fun (V,t,_) ↦ (V,t)

theorem read_exact (V : Change n) (t : Bits) :
    read n (enc V ++ t) = some (V,t) := by
  obtain ⟨c,hc,_⟩ := decode_spec V t
  rw [read,hc]
  rfl

def readCost (V : Change n) :=
  ((decode n (enc V)).get (by
    obtain ⟨_,he,_⟩ := decode_spec V []
    rw [List.append_nil] at he
    rw [he]
    rfl)).2.2

theorem read_cost (V : Change n) :
    decode n (enc V) = some (V,[],readCost V) ∧ readCost V ≤ 2*(enc V).length := by
  obtain ⟨c,he,hb⟩ := decode_spec V []
  rw [List.append_nil] at he
  simp only [readCost,Option.get_of_eq_some _ he]
  exact ⟨he,hb⟩

theorem length (V : Change n) : (enc V).length = 2 * matrixSize V := by
  simp only [enc,flat_length,DirectionBits.length,matrixSize,Finset.mul_sum]

def emit (V : Change n) :=
  WireWriter.collect WireWriter.signed ((List.ofFn (fun i ↦ V i)).flatMap List.ofFn)

theorem emit_spec (V : Change n) :
    Writes (emit V) (enc V) (QueueBuild.limit SignedOutput.bound) := by
  unfold emit enc
  rw [WireWriter.collect_eq, WireWriter.signed_eq]
  simpa only [List.flatMap_assoc,vector] using
    writes put integer signed (fun _ ↦ List.cons_ne_nil _ _)
      ((List.ofFn (fun i ↦ V i)).flatMap List.ofFn)

def run (B : RationalBasis n) : Option (Bits × ℕ × ℕ) := do
  let (V,s,t) ← WordPrinted.run B
  let (xs,u) := emit V
  return (xs,s,t+u)

theorem execution : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (B : RationalBasis d),
    ∃ V s t, ∃ hv : IsUnit (Matrix.det (V : Change d)),
      run B = some (enc V,s,t) ∧
      (∀ tail, read d (enc V ++ tail) = some (V,tail)) ∧
      t ≤ p.eval B.encodingSize ∧
      basis_reduction_condition_i (B.basisAfterUnimodular V hv) ∧
      Stable (B.basisAfterUnimodular V hv) ∧
      (EuclideanSpace.equiv (Fin d) ℝ).symm ''
        matrix_generated_lattice (B.basisMatrix.map (Rat.castHom ℝ)) =
        Submodule.span ℤ (Set.range (B.basisAfterUnimodular V hv)) := by
  obtain ⟨p,hp⟩ := PrintedUniform.execution
  let q := QueueBuild.limit SignedOutput.bound
  refine ⟨p+q.comp (2*p),?_⟩
  intro d B
  obtain ⟨V,s,t,hv,ht,_,hb,hs,hf,hl⟩ := hp B
  obtain ⟨u,hu,hb'⟩ := emit_spec V
  refine ⟨V,s,t+u,hv,?_,read_exact V,?_,hs,hf,hl⟩
  · simp [run,ht,hu]
  · rw [eval_add,eval_comp,eval_mul,eval_ofNat]
    rw [length] at hb'
    exact Nat.add_le_add ((Nat.le_add_right _ _).trans hb)
      (hb'.trans (evalMono q (Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans hb))))

end FlatnessBits.MatrixWrite

/-! The previous round writes the change matrix for the next round.
The subtotal charges the signed digit instructions, the arithmetic,
and the writes, including the initial identity and the last answer. -/
namespace FlatnessBits.WriteLoop
open Conforti96 PrintedRun RationalSweep RationalAdjacent Polynomial
open MatrixWrite (enc emit read decode readCost)
variable {n : ℕ} (B : RationalBasis n)

def loop : ℕ → Bits → Option (Bits × ℕ × ℕ)
  | 0, _ => none
  | m+1, xs => do
    let (U,[],r) ← decode n xs | none
    let (V,t) ← WordSweep.run B U n
    let (j,u) ← WordAdjacent.run B V
    match j with
    | none =>
      let (ys,a) := emit V
      return (ys,0,r+t+u+a)
    | some i =>
      let (ys,a) := emit (interchange V i)
      let (zs,s,w) ← loop m ys
      return (zs,s+1,r+t+u+a+w)

def run : Option (Bits × ℕ × ℕ) := do
  let (xs,t) := emit (1 : Change n)
  let (ys,s,u) ← loop B (limit B) xs
  return (ys,s,t+u)

theorem emit_bound (V : Change n) {a : ℕ} (h : RestoreSize.matrixSize V ≤ a) :
    emit V = (enc V,(emit V).2) ∧
    (emit V).2 ≤ (QueueBuild.limit SignedOutput.bound).eval (2*a) := by
  obtain ⟨u,he,hu⟩ := MatrixWrite.emit_spec V
  rw [MatrixWrite.length] at hu
  rw [he]
  exact ⟨rfl,hu.trans (evalMono _ (Nat.mul_le_mul_left _ h))⟩

def traffic : ℕ → Change n → ℕ
  | 0, _ => 0
  | m+1, U =>
    let V := sweep B U n
    readCost U + match pick B V with
    | none => (emit V).2
    | some i => (emit (interchange V i)).2 + traffic m (interchange V i)

theorem replay (m : ℕ) (U : Change n) :
    loop B m (enc U) = (WordPrinted.loop B m U).map
      fun (V,s,t) ↦ (enc V,s,t + traffic B m U) := by
  induction m generalizing U with
  | zero => rfl
  | succ m ih =>
    have hr := (MatrixWrite.read_cost U).1
    have hw (V : Change n) := (emit_bound V le_rfl).1
    cases hp : pick B (sweep B U n) with
    | none =>
      simp only [loop,hr,WordPrinted.loop,WordSweep.execution,WordAdjacent.execution,
        Option.bind_eq_bind,Option.bind_some,hp,traffic,Option.pure_def,Option.map_some]
      rw [hw (sweep B U n)]
      simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    | some i =>
      simp only [loop,hr,WordPrinted.loop,WordSweep.execution,WordAdjacent.execution,
        Option.bind_eq_bind,Option.bind_some,hp,traffic,Option.pure_def]
      rw [hw (interchange (sweep B U n) i)]
      simp only [ih]
      cases hh : WordPrinted.loop B m (interchange (sweep B U n) i) with
      | none => rfl
      | some ans =>
        obtain ⟨X,s,t⟩ := ans
        simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem traffic_bound : ∃ q : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d)
    (m : ℕ) (U : Change d), IsUnit U.det → phi A U ≤ phi A 1 →
    traffic A m U ≤ 4 * RestoreSize.matrixSize U + m * q.eval A.encodingSize := by
  obtain ⟨p,hp⟩ := PrintedLength.polynomial
  refine ⟨(QueueBuild.limit SignedOutput.bound).comp (2*p) + 4*p,?_⟩
  intro d A m
  simp only [eval_add,eval_comp,eval_mul,eval_ofNat]
  induction m with
  | zero => intros; simp [traffic]
  | succ m ih =>
    intro U hu hu'
    obtain ⟨hv,he,hc⟩ := complete A U hu
    have hv' : phi A (sweep A U d) ≤ phi A 1 := by
      rwa [← invariant A U _ hu hv he]
    have h := hp A _ hv hv' hc
    have hread := (MatrixWrite.read_cost U).2
    rw [MatrixWrite.length] at hread
    rw [traffic,Nat.succ_mul m]
    refine Nat.add_le_add (by omega) ?_
    cases e : pick A (sweep A U d) with
    | none => have ht := (emit_bound _ h).2; dsimp only; omega
    | some i =>
      obtain ⟨ht,hd⟩ := (PrintedRun.step A U hu i e).progress
      have hi := ih _ ht (by omega)
      have hnext : RestoreSize.matrixSize (interchange (sweep A U d) i) ≤ p.eval A.encodingSize := by
        rwa [WordPrintedLimit.swap_size]
      have hout := (emit_bound _ hnext).2
      change (emit (interchange (sweep A U d) i)).2 + traffic A m (interchange (sweep A U d) i) ≤ _
      omega

theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (A : RationalBasis d),
    ∃ V s t, ∃ hv : IsUnit (Matrix.det (V : Change d)),
      run A = some (enc V,s,t) ∧
      (∀ tail, read d (enc V ++ tail) = some (V,tail)) ∧
      s < limit A ∧ t ≤ p.eval A.encodingSize ∧
      basis_reduction_condition_i (A.basisAfterUnimodular V hv) ∧
      Stable (A.basisAfterUnimodular V hv) ∧
      (EuclideanSpace.equiv (Fin d) ℝ).symm ''
        matrix_generated_lattice (A.basisMatrix.map (Rat.castHom ℝ)) =
        Submodule.span ℤ (Set.range (A.basisAfterUnimodular V hv)) := by
  obtain ⟨p,hp⟩ := PrintedUniform.execution
  obtain ⟨q,hq⟩ := traffic_bound
  let rounds : Polynomial ℕ := 3*(((X+(X+4*X))*X)*X+1)
  let init := (QueueBuild.limit SignedOutput.bound).comp (2*(2*X*X))
  refine ⟨init+(p+(4*(2*X*X)+rounds*q)),?_⟩
  intro d A
  obtain ⟨V,s,t,hv,he,hs,hb,hc,hf,hl⟩ := hp A
  obtain ⟨hw,hi⟩ := emit_bound _ (PrintedUniform.identity A)
  have lim : limit A ≤ rounds.eval A.encodingSize := by
    have hn := PrintedLength.dimension A
    simp only [rounds,eval_mul,eval_add,eval_ofNat,eval_one,eval_X,PrintedRun.limit]
    gcongr
  refine ⟨V,s,(emit (1 : Change d)).2 + (t + traffic A (limit A) 1),hv,?_,
    MatrixWrite.read_exact V,hs,?_,hc,hf,hl⟩
  · unfold WordPrinted.run at he
    rw [run,hw]
    simp only [replay,he,Option.map_some,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · rw [eval_add,eval_add,eval_add,eval_mul,eval_ofNat,eval_mul,eval_mul,eval_ofNat,eval_X,eval_mul]
    refine Nat.add_le_add ?_ (Nat.add_le_add ((Nat.le_add_right _ _).trans hb)
      ((hq A _ _ (by simp) le_rfl).trans (Nat.add_le_add (Nat.mul_le_mul_left _ (PrintedUniform.identity A)) (Nat.mul_le_mul_right _ lim))))
    simpa only [init,eval_comp,eval_mul,eval_ofNat,eval_X] using hi

end FlatnessBits.WriteLoop

namespace FlatnessBits.MatrixWrite
open ReadSystem Conforti96 RestoreSize
variable {n : ℕ}

theorem many_cost {α : Type} (get : Parser α) (put : α → Bits) (cost : α → ℕ)
    (h : ∀ a xs, get (put a ++ xs) = some (a,xs,cost a))
    (v : Fin n → α) (xs : Bits) :
    many get n ((List.ofFn v).flatMap put ++ xs) = some (v,xs,∑ i, cost (v i)) := by
  induction n generalizing xs with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → α) = v := Subsingleton.elim _ _
    simp [many,e]
  | succ n ih =>
    rw [List.ofFn_succ,List.flatMap_cons,List.append_assoc,many,Fin.sum_univ_succ]
    have hh : Fin.cons (v 0) (fun i : Fin n ↦ v i.succ) = v := Fin.cons_self_tail v
    simp only [h,Option.bind_eq_bind,Option.bind_some,ih,hh,Option.pure_def]

theorem row_cost (v : Fin n → ℤ) (xs : Bits) :
    many RowDigits.signed n (vector v ++ xs) =
      some (v,xs,3*EncodingSize.integerVector v + n) := by
  have h (z : ℤ) (ys : Bits) :
      RowDigits.signed (integer z ++ ys) = some (z,ys,3*EncodingSize.integer z + 1) := by
    rw [RowDigits.signed_eq,ReadDigits.int_spec,EncodingSize.integer_eq]
    congr 2
  rw [vector,many_cost _ _ (fun z ↦ 3*EncodingSize.integer z + 1) h]
  simp [Finset.sum_add_distrib,← Finset.mul_sum,EncodingSize.integerVector_eq_sum]

theorem exact_read (V : Change n) : readCost V = 3*matrixSize V + n*n := by
  have h := (read_cost V).1
  have hh := many_cost _ _ (fun v ↦ 3*EncodingSize.integerVector v + n)
    (row_cost (n := n)) (fun i ↦ V i) []
  rw [List.append_nil] at hh
  rw [decode,enc,hh] at h
  simpa [matrixSize,Finset.sum_add_distrib,← Finset.mul_sum] using
    (Prod.mk.inj (Prod.mk.inj (Option.some.inj h)).2).2.symm

theorem writer_length (V : Change n) : (enc V).length < (emit V).2 := by
  have h (vs : List ℤ) :
      (WireWriter.collect WireWriter.signed vs).1.length <
        (WireWriter.collect WireWriter.signed vs).2 := by
    rw [WireWriter.collect_eq]
    cases vs with
    | nil => simp [QueueBuild.collect,RoutineRun.attached]
    | cons z zs =>
      rw [QueueBuild.collect]
      cases WireWriter.signed z with
      | mk a t =>
        cases QueueBuild.collect WireWriter.signed zs with
        | mk b u =>
          rw [QueueFields.cat_spec,List.length_append]
          omega
  obtain ⟨u,he,_⟩ := emit_spec V
  have ht : (emit V).1.length < (emit V).2 := h _
  rw [he] at ht ⊢
  exact ht

end FlatnessBits.MatrixWrite

namespace FlatnessBits.WriteLoop
open Conforti96 MatrixWrite PrintedRun RationalSweep RationalAdjacent
variable {n : ℕ} (B : RationalBasis n)

theorem output_lt {m : ℕ} {U V : Change n} {s : ℕ}
    (h : PrintedRun.loop B m U = some (V,s)) :
    (enc V).length < traffic B m U := by
  induction m generalizing U s with
  | zero => simp [PrintedRun.loop] at h
  | succ m ih =>
    rw [PrintedRun.loop] at h
    rw [traffic]
    cases hp : pick B (sweep B U n) with
    | none =>
      have he : sweep B U n = V := (Prod.mk.inj (show (sweep B U n,0) = (V,s) by
        simpa [hp] using h)).1
      subst V
      exact (writer_length _).trans_le (Nat.le_add_left _ _)
    | some i =>
      cases ht : PrintedRun.loop B m (interchange (sweep B U n) i) with
      | none => simp [hp,ht] at h
      | some r =>
        obtain ⟨W,k⟩ := r
        have e : (W,k+1) = (V,s) := by simpa [hp,ht] using h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact (ih ht).trans_le ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))

theorem budget_positive {xs : Bits} {s t : ℕ} (h : WriteLoop.run B = some (xs,s,t)) :
    xs.length < t := by
  obtain ⟨u,he,_⟩ := MatrixWrite.emit_spec (1 : Change n)
  obtain ⟨V,k,hv,hk,_⟩ := finished B
  have hb := output_lt B (m := limit B) (U := 1) hk
  unfold PrintedRun.run at hk
  simp only [WriteLoop.run,he,replay,WordPrinted.replay,hk,Option.map_some,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def] at h
  obtain ⟨rfl,hst⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hst
  omega

end FlatnessBits.WriteLoop

/-! Deliver the written matrix to the existing displacement-ellipsoid
postprocessor. No extra witness is supplied by the caller. -/
namespace FlatnessBits.StagedReduction
open Columns Conforti96 Polynomial FlatnessGeometry
variable {n : ℕ}

def run (B : RationalBasis n) : Option (Change n × ℕ) := do
  let (xs,_,t) ← WriteLoop.run B
  let (V,[],u) ← MatrixWrite.decode n xs | none
  return (V,t+u)

theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (B : RationalBasis d),
    ∃ V t, run B = some (V,t) ∧ Checked.admissible B.basisMatrix V = true ∧
      t ≤ p.eval B.encodingSize := by
  obtain ⟨p,hp⟩ := WriteLoop.certified
  refine ⟨3*p,?_⟩
  intro d B
  obtain ⟨V,s,t,hv,ht,_,_,hb,hs,hf,_⟩ := hp B
  have hl := WriteLoop.budget_positive B ht
  obtain ⟨hr,hu⟩ := MatrixWrite.read_cost V
  refine ⟨V,t+MatrixWrite.readCost V,?_,?_,?_⟩
  · simp [run,ht,hr]
  · exact (Checked.admissible_iff _ _).mpr ⟨B.2,hv,of_printed B V hv ⟨hs,hf⟩⟩
  · rw [eval_mul,eval_ofNat]
    omega

def solve (B : RationalBasis n) (a : Fin n → ℚ) : Option (Bits × ℕ) := do
  let (V,t) ← run B
  let (z,u) ← WordSingleChange.run B.basisMatrix a V
  return (z,t+u)

theorem ellipsoid (d : ℕ) : ∃ p : Polynomial ℕ, ∀ (B : RationalBasis d) (a : Fin d → ℚ),
    ∃ (c : FromReduction.Cert (E B.basisMatrix a)) (t : ℕ),
      solve B a = some (encodeSharp c,t) ∧ (encodeSharp c).length < t ∧
      t ≤ p.eval (rational_linear_system_encoding_size B.basisMatrix a) := by
  obtain ⟨p,hp⟩ := certified
  obtain ⟨q,hq⟩ := WordSingleChange.correct d
  refine ⟨p+q,?_⟩
  intro B a
  obtain ⟨V,t,ht,ha,hb⟩ := hp B
  obtain ⟨u,hu,bu⟩ := hq _ a V ha
  obtain ⟨hd,hv,hf⟩ := (Checked.admissible_iff _ _).mp ha
  obtain ⟨c,hc⟩ := FromReduction.solve_correct _ a _ V hd
    (Matrix.nonsing_inv_mul _ hv) (Matrix.mul_nonsing_inv _ hv) hf
  rw [hc] at hu
  refine ⟨c,t+u,by simp [solve,ht,hu],?_,?_⟩
  · obtain ⟨_,hw⟩ := WordPostBits.certified
    obtain ⟨v,hv',_⟩ := hw _ a _ V hd (Matrix.nonsing_inv_mul _ hv) (Matrix.mul_nonsing_inv _ hv) hf
    rw [hc] at hv'
    have len := WordEllipsoid.output_size _ _ _ _ hv'
    have he := WordUnimodularInverse.execution V hv
    simp [WordSingleChange.run,he,hv'] at hu
    omega
  · rw [eval_add]
    exact Nat.add_le_add (hb.trans (evalMono p (Nat.le_add_right _ _))) bu

end FlatnessBits.StagedReduction
