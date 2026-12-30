/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_22.Program

/-! A single polynomial for both reductions, before selecting n, b,
the rational query, the inequality type or the solver's answer. -/
namespace Mix722.Machine
open EllipsoidCut.Grid
variable {n : ℕ}

section Bounds

abbrev Poly (f : ℕ → ℕ) := Rate id f
lemma arg : Poly id := Rate.small fun _ => le_rfl
lemma constP (c : ℕ) : Poly (fun _ => c) := Rate.const _ _

lemma wide_poly : Poly wide := by
  have h := arg.add (constP 1)
  have u := (constP 1000).mul h
  have s := ((constP 2).mul ((h.mul u).add (h.mul (constP 3)))).add (constP 3)
  exact (constP 100).mul ((s.add u).add (constP 1))

lemma idx_poly : Poly indexBits := arg.add (constP 4)
lemma path_poly : Poly pathBits := (arg.add (constP 2)).mul idx_poly
lemma arc_poly : Poly arcBits :=
  ((constP 1).add ((constP 2).mul idx_poly)).add wide_poly
lemma scan_poly : Poly scan := by
  have a := arg.add (constP 2)
  exact (a.mul a).mul (path_poly.add arc_poly)
lemma traffic_poly : Poly traffic := by
  have lists := ((constP 2).add ((constP 12).mul (arg.add (constP 1)))).mul scan_poly
  exact ((constP 2).mul lists).add ((constP (8+6+12)).mul scan_poly)
lemma compare_poly : Poly compareBill :=
  (wide_poly.cap.add wide_poly.cap).add (wide_poly.add wide_poly).bits
lemma batch_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun L => batch L (f L)) :=
  scan_poly.add (arg.mul (h.add ((constP 3).mul scan_poly)))
lemma layers_poly : Poly allLayers := by
  have t := ((traffic_poly.add compare_poly).add compare_poly).add compare_poly
  have c := scan_poly.add (arg.mul t)
  exact (arg.add (constP 1)).mul (batch_poly (batch_poly c))
lemma emit_poly : Poly emitWork := by
  have s := ((traffic_poly.add compare_poly).add compare_poly).add wide_poly.cap
  exact (((constP 3).mul idx_poly).add (batch_poly s)).add (batch_poly (batch_poly s))
lemma build_poly : Poly buildWork := by
  have r := (idx_poly.add (arg.mul (idx_poly.add (constP 1)))).add ((constP 2).mul scan_poly)
  have w := ((constP 3).mul idx_poly).add ((arg.add (arg.mul arg)).mul arc_poly)
  exact ((r.add layers_poly).add emit_poly).add w
lemma resume_poly : Poly resumeWork := by
  have r := (constP 1).add ((constP 2).mul ((constP 1).add ((constP 2).mul idx_poly)))
  exact (((r.add scan_poly).add (constP 1)).add path_poly).add (constP 2)

end Bounds

/-- All addresses, generated layers and arc slots fit the tapes billed
in Select, with a full linear pass allowed for every access. -/
theorem storage (B : Vector ℚ n) (Y : Vector ℚ (n+1)) (wrap : Bool) :
    let L := size B.get Y.get
    (n+2).size ≤ indexBits L ∧
    (∀ i : Fin (n+2), i.val.size ≤ indexBits L) ∧
    (n+n*n)*slot L ≤ scan L ∧
    (∀ d ≤ n, ∀ i j,
      ((atPair (layers B.get Y.get L d).1 i j).length+1)*indexBits L ≤ pathBits L) ∧
    ∀ l e, (build B Y wrap).1.image.lookup l = some e →
      1 + e.1.val.size + e.2.1.val.size + EncodingSize.rational e.2.2 ≤ arcBits L := by
  have hn := n_le B.get Y.get
  refine ⟨Nat.size_le.mpr ?_,vertex_width hn,Nat.mul_le_mul_right _ ?_,?_,
    emitted_width B Y wrap⟩
  · apply lt_of_le_of_lt _ Nat.lt_two_pow_self
    unfold indexBits
    omega
  · have h := Nat.mul_le_mul hn hn
    nlinarith
  · intro d hd i j
    exact path_width hn _ (((layer_bound B.get Y.get d hd).1 i j).trans
      (Nat.succ_le_succ hd))

/-- Even a malformed reply can only trigger at most one lookup.
The match inspects at most two labels and the next list constructor. -/
theorem resume_bound (B : Vector ℚ n) (Y : Vector ℚ (n+1)) (wrap : Bool)
    (r : Option (List (Label n))) :
    (resume (build B Y wrap).1 r).2 ≤ resumeWork (size B.get Y.get) := by
  obtain ⟨_,hb,_,ht,_⟩ := build_spec B Y wrap
  have hn : n+1 ≤ size B.get Y.get := by
    apply le_trans _ (Nat.le_add_left _ _)
    calc
      n+1 = ∑ _ : Fin (n+1), 1 := by simp
      _ ≤ EncodingSize.rationalVector Y.get :=
        Finset.sum_le_sum fun i _ => by rw [EncodingSize.rational_eq]; omega
  have hp (i j : Fin n) :
      (reportPair (build B Y wrap).1 i j).2 ≤ resumeWork (size B.get Y.get) := by
    have hw : ((i :: atPair (build B Y wrap).1.paths i j).length+1)*
        indexBits (size B.get Y.get) ≤ pathBits (size B.get Y.get) := by
      have := ht i j
      exact Nat.mul_le_mul_right _ (by rw [List.length_cons]; omega)
    simp only [reportPair,hb,resumeWork]
    omega
  unfold resume
  split
  · exact Nat.le_add_left 2 _
  · exact hp _ _
  · exact hp _ _
  · dsimp only
    rw [hb]
    unfold resumeWork
    omega

/-- One invocation of the external graph solver. Its own operations are
outside the reduction bill. Its input contains no original mixing data. -/
def run (B : Vector ℚ n) (Y : Vector ℚ (n+1)) (wrap : Bool)
    (solver : Image n → Option (List (Label n))) : Option (List (Fin n)) × ℕ :=
  let p := build B Y wrap
  let w := solver p.1.image
  let out := resume p.1 w
  (out.1,p.2 + out.2)

/-- The graph equivalence and construction bound are unconditional.
The recovery contract quantifies over all correct answers to this one
graph instance, including a report of absence. -/
theorem uniform_reduction :
    ∃ π : Polynomial ℕ, ∀ {n : ℕ} (B : Vector ℚ n) (Y : Vector ℚ (n+1)) (wrap : Bool),
      let p := build B Y wrap
      let L := size B.get Y.get
      Exact B.get Y.get wrap p.1.image ∧ p.1.image.nodes ≤ 2*n+2 ∧
      Fintype.card (Label n) = n+n*n ∧
      ((∃ s, Violation B.get Y.get wrap s) ↔ ∃ w, p.1.image.Witness wrap w) ∧
      p.2 ≤ π.eval L ∧
      ∀ solver : Image n → Option (List (Label n)),
        (run B Y wrap solver).2 ≤ π.eval L ∧
        (p.1.image.Answer wrap (solver p.1.image) →
          Correct B.get Y.get wrap (run B Y wrap solver).1) := by
  obtain ⟨π,hπ⟩ := build_poly.add resume_poly
  refine ⟨π,?_⟩
  intro n B Y wrap
  have hg := (build_spec B Y wrap).1
  have ht := (build_spec B Y wrap).2.2.2.2
  have hp := hπ (size B.get Y.get)
  refine ⟨hg,hg.1.le.trans (by omega),by simp [Label],reduction hg,
    ht.trans ((Nat.le_add_right _ _).trans hp),?_⟩
  intro solver
  exact ⟨(Nat.add_le_add ht (resume_bound B Y wrap _)).trans hp,
    fun h => (resume_spec B Y wrap _ h).1⟩

/-- The user-facing statement also applies to arbitrary rational
coordinate functions. The executable interface takes their stored vectors. -/
theorem both_graphs (b : Fin n → ℚ) (y : Fin (n+1) → ℚ) :
    (HasViolatedMixingTypeOneInequality b y ↔
      ∃ w, (build (Vector.ofFn b) (Vector.ofFn y) false).1.image.Witness false w) ∧
    (HasViolatedMixingTypeTwoInequality b y ↔
      ∃ w, (build (Vector.ofFn b) (Vector.ofFn y) true).1.image.Witness true w) := by
  have h (wrap : Bool) := reduction (build_spec (Vector.ofFn b) (Vector.ofFn y) wrap).1
  have hb : (Vector.ofFn b).get = b := funext fun _ => Vector.get_ofFn _ _
  have hy : (Vector.ofFn y).get = y := funext fun _ => Vector.get_ofFn _ _
  rw [hb,hy] at h
  exact ⟨h false,h true⟩

end Mix722.Machine
