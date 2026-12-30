/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerPaths

/-! Exact decomposition at the outer projection. A missing interval
executes no level processing. A present interval can still have zero
divisible layers, or no residuals despite positive descent costs. -/
namespace FlatnessBits.LayerBill
open BranchSearch BranchTape LayerLedger LayerFeed LayerSlices
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (d : Fin (n + 1) → ℤ)

def records (l u : ℚ) (rs : Queue (n + 1)) (t : ℕ) : Prop :=
  let c := makeCut d l u
  ∃ a g v, ∃ es : List (Entry n),
    RowTransform.cut d l u = some (c,a) ∧
    RowGcd.run d = some ((coefficientGcd d).natAbs,g) ∧
    MeasuredLevels.run l u = some (c.levels,v) ∧
    es.map Entry.level = allowed c c.levels ∧
    (∀ e ∈ es, actual c A b e) ∧
    rs = returned c es ∧
    t = a + (g + (v + total c A b g c.levels es))

def bill (rs : Queue (n + 1)) (t : ℕ) : Prop :=
  let s : SystemReader.Input := ⟨m, n + 1, A, b⟩
  ∃ x v, DirectionExtrema.run n (DirectionBits.input A b d) =
      some (Projection.extrema A b d,x) ∧
    t = (PlainDirection.write s d).2 + (x+v) ∧
    match Projection.extrema A b d with
    | none => rs = [] ∧ v = 0
    | some (l,u) => records A b d l u rs v

theorem complete (hp : IsCompact (rational_matrix_polyhedron A b)) (hd : d ≠ 0)
    {rs : Queue (n + 1)} {t : ℕ}
    (ht : project ⟨m, n + 1, A, b⟩ d = some (rs, t)) : bill A b d rs t := by
  obtain ⟨_,hf⟩ := DirectionExtrema.certified n
  obtain ⟨x,hx,_⟩ := hf A b d
  have he : (PlainDirection.write ⟨m, n + 1, A, b⟩ d).1 = DirectionBits.input A b d :=
    (PlainDirection.written _ _).2.1
  rw [project,expand,consume,he,feed,hx,Option.bind_some] at ht
  cases hi : Projection.extrema A b d with
  | none =>
    rw [hi] at ht
    simp only [branch,pay,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ht
    refine ⟨x,0,hx,ht.2.symm,?_⟩
    rw [hi]; exact ⟨ht.1.symm,rfl⟩
  | some p =>
    obtain ⟨l,u⟩ := p
    let c := makeCut d l u
    have hc : c.Valid A b := (ProjectedLayers.exact A b hp hd hi).1
    obtain ⟨_,hr⟩ := RowTransform.cut_bound
    obtain ⟨a,ha,_⟩ := hr d l u
    obtain ⟨_,hg⟩ := RowGcd.certified
    obtain ⟨g,hg,_⟩ := hg d
    obtain ⟨_,hv⟩ := MeasuredLevels.certified
    obtain ⟨v,hv,_⟩ := hv l u
    obtain ⟨es,hs,he,hw⟩ := performed c A b hc hp hg c.levels
    change LayerFeed.scan (makeCut d l u) A b (coefficientGcd d).natAbs (Levels.levels l u) =
      some (returned c es,total c A b g c.levels es) at hw
    rw [hi] at ht
    simp only [branch,batch,feed,ha,hg,hv,Option.bind_some,hw,pay,Option.map_some,
      Option.some.injEq,Prod.mk.injEq] at ht
    refine ⟨x,a+(g+(v+total c A b g c.levels es)),hx,ht.2.symm,?_⟩
    rw [hi]
    exact ⟨a,g,v,es,ha,hg,hv,hs,he,ht.1.symm,rfl⟩

theorem injective {rs : Queue (n + 1)} {t : ℕ} (hb : bill A b d rs t) :
    ∀ r ∈ rs, Function.Injective r.path.apply := by
  obtain ⟨x,v,_,_,h⟩ := hb
  intro r hr
  cases hi : Projection.extrema A b d with
  | none =>
    rw [hi] at h
    rw [h.1] at hr
    contradiction
  | some p =>
    obtain ⟨l,u⟩ := p
    rw [hi] at h
    change records A b d l u rs v at h
    obtain ⟨a,g,w,es,_,_,_,_,hs,rfl,_⟩ := h
    obtain ⟨e,hm,he⟩ := List.mem_filterMap.mp hr
    have hgood := LayerPaths.run m n _ _ _ e.answer e.steps (hs e hm).1
    exact LayerPaths.lifted (makeCut d l u) (NormalForm.transform_spec d).1
      _ hgood r he

end FlatnessBits.LayerBill
