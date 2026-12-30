/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetailedInput

/-! The bit-string classifier and the arithmetic reference implementation
agree even on the particular row chosen when the interior is empty.
Their instruction subtotals are kept separate. -/
namespace FlatnessBits.CaseAgreement
open WordCases (Case)
open SystemReader
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem empty (h : rational_matrix_polyhedron A b = ∅) :
    ∃ u, WordCases.run A b = some (.empty, u) :=
  ⟨WordExtrema.cost A b 0, by simp [WordCases.run, WordExtrema.execution,
    (ZeroImage.zero_none A b).mpr h]⟩

theorem compact (U : Matrix (Fin m) (Fin (n + 1)) ℚ)
    (hc : IsCompact (rational_matrix_polyhedron U b))
    (hn : (rational_matrix_polyhedron U b).Nonempty) :
    WordCases.run U b =
      some ((BranchSearch.scan U b).elim .full Case.fixed, WordCases.total U b) := by
  simp [WordCases.run, WordExtrema.execution, (ZeroImage.zero_pair U b).mpr hn,
    WordBounded.execution, BoundedTest.complete U b hn hc, WordRows.scan_spec U b hc hn,
    WordCases.total]

theorem positive (U : Matrix (Fin m) (Fin (n + 1)) ℚ)
    (a : Case m) (h : RowClassification.correct U b a) :
    ∃ u, WordCases.run U b = some (a, u) := by
  cases a with
  | empty => exact empty U b h
  | unbounded =>
    have hb : BoundedTest.check U b = false :=
      Bool.eq_false_iff.mpr (fun e ↦ h.2 (BoundedTest.sound U b e).isBounded)
    refine ⟨WordExtrema.cost U b 0 + WordBounded.cost U b, ?_⟩
    simp [WordCases.run, WordExtrema.execution, (ZeroImage.zero_pair U b).mpr h.1,
      WordBounded.execution, hb]
  | full =>
    refine ⟨WordCases.total U b, ?_⟩
    rw [compact b U h.1 (h.2.mono interior_subset), DomainTest.scan_none U b h.2 h.1]
    rfl
  | fixed i =>
    refine ⟨WordCases.total U b, ?_⟩
    rw [compact b U h.1 h.2.1, h.2.2.1]
    rfl

theorem reflected (a : Case m) (t : ℕ)
    (hr : DetailedInput.decideInput ⟨m, n, A, b⟩ (system A b) = some (a, t)) :
    ∃ u, WordCases.run A b = some (a, u) := by
  cases n with
  | succ n =>
    obtain ⟨_, hp⟩ := RowClassification.detailed n
    obtain ⟨z, v, hz, _, ha⟩ := hp A b
    change RowClassification.inspect A b (system A b) = _ at hr
    rw [hz] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    exact positive b A z ha
  | zero =>
    obtain ⟨_, hp⟩ := SerializedDomain.certified 0
    obtain ⟨v, hv, _⟩ := hp A b
    simp only [DetailedInput.decideInput, hv, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hr
    rw [← hr.1]
    have hl := DetailedInput.leaf A b
    cases e : DomainTest.check A b <;> rw [e] at hl
    · exact empty A b hl
    · have hn := hl.2.mono interior_subset
      refine ⟨WordExtrema.cost A b 0 + WordBounded.cost A b, ?_⟩
      have he := (ZeroImage.zero_pair A b).mpr hn
      rw [Subsingleton.elim (0 : Fin 0 → ℤ) ![]] at he
      simp [WordCases.run, WordExtrema.execution, he,
        WordBounded.execution, BoundedTest.complete A b hn hl.1]

theorem exact_case (a : Case m) (t : ℕ)
    (hr : DetailedInput.run (system A b) = some (⟨m, a⟩, t)) :
    WordCases.agrees A b a ∧ ∃ u, WordCases.run A b = some (a, u) ∧
      u ≤ WordCases.total A b := by
  obtain ⟨_, hp⟩ := CanonicalInput.encoded
  obtain ⟨_, he, _⟩ := hp ⟨m, n, A, b⟩
  simp only [Input.encode] at he
  obtain ⟨_, hq⟩ := DetailedInput.decided n
  obtain ⟨c, v, hc, _⟩ := hq A b
  simp only [DetailedInput.run, he, hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at hr
  have e : c = a := eq_of_heq (Sigma.mk.inj hr.1).2
  subst c
  obtain ⟨u, hu⟩ := reflected A b a v hc
  obtain ⟨z, k, hk, ha, hb⟩ := WordCases.execution A b
  rw [hu] at hk
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hk)
  exact ⟨ha, u, hu, hb⟩

end FlatnessBits.CaseAgreement
