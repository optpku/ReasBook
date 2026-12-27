/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_45_Criterion

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

open LocalField IsNonarchimedeanLocalField
variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

set_option maxHeartbeats 1200000 in
lemma exists_small (F : Type v) [Field F] [Algebra F E] [IsGaloisGroup G F E]
    (hO : ∀ g : G,g • (𝒪[E] : Subring E) = 𝒪[E])
    (σ : G) (hσ : ∀ g : G,g ∈ Subgroup.zpowers σ) :
    letI := integerUnitsMulDistribMulAction hO
    ∃ H : Subgroup 𝒪[E]ˣ, Finite (𝒪[E]ˣ ⧸ H) ∧
      (∀ x ∈ H, ∀ g : G, g • x ∈ H) ∧
      (∀ x ∈ H, ((∏ g : G,g • x) = 1 → ∃ z ∈ H, σ • z = x*z) ∧
        (σ • x = x → ∃ z ∈ H, (∏ g : G, g • z) = x)) := by
  classical
  let e := valueGroupWithZeroIsoInt E
  let f : ValueGroupWithZero E →*₀ ℤᵐ⁰ := { e.toMonoidHom with map_zero' := map_zero e }
  let v := Valuation.map f e.strictMono.monotone (valuation E)
  have hv : Function.Surjective v := e.surjective.comp ValuativeRel.valuation_surjective
  haveI : v.Compatible := ⟨fun x y => ((valuation E).vle_iff_le).trans e.strictMono.le_iff_le.symm⟩
  have h := invariant hO v
  obtain ⟨P,C,hc,hb,hh,hP⟩ := projection F v h
  obtain ⟨L,ha,hs,hp,hm,hr,hi,hz,hinv⟩ := levels v h P C hc hb hh hP
  have ho (n) := open_levels v hv (L n) (hr n)
  obtain ⟨H,hH,hmem⟩ := small_units v (L 0) (ho 0) hi
    (fun a h b e => ha (Nat.zero_le 1) (hm 0 a h b e)) hinv
  letI := hH
  letI := integerUnitsMulDistribMulAction hO
  let j := (𝒪[E] : Subring E).subtype.toMonoidHom.comp (Units.coeHom _)
  have hj : Function.Injective j := fun _ _ h => Units.ext (Subtype.ext h)
  have hact (g : G) (x : 𝒪[E]ˣ) : j (g • x) = g • j x := rfl
  have hn (x : 𝒪[E]ˣ) : j (∏ g : G,g • x) = prodG G (j x) := by rw [map_prod];rfl
  refine ⟨H,hH,?_,?_⟩
  · intro x hx g
    rw [hmem] at hx ⊢
    change j x-1 ∈ L 0 at hx
    change j (g • x)-1 ∈ _
    rw [hact]
    simpa [smul_sub,smul_one] using hs 0 _ hx g
  · intro x hx
    have he := solve_both L ha hs hm P hp hP v h ho hi hz σ hσ (j x) ((hmem x).mp hx)
    constructor
    · intro ht
      obtain ⟨z,hz,he⟩ := he.1 (by rw [← hn,ht,map_one])
      obtain ⟨u,hu⟩ := near_unit v z (hi _ hz)
      change j u = z at hu
      exact ⟨u,(hmem u).mpr (show j u - 1 ∈ L 0 by rw [hu];exact hz),
        hj (by rw [map_mul,hact,hu,he])⟩
    · intro ht
      obtain ⟨z,hz,he⟩ := he.2 (by rw [← hact,ht])
      obtain ⟨u,hu⟩ := near_unit v z (hi _ hz)
      change j u = z at hu
      exact ⟨u,(hmem u).mpr (show j u - 1 ∈ L 0 by rw [hu];exact hz),
        hj (by rw [hn,hu,he])⟩

lemma small (F : Type v) [Field F] [Algebra F E] [IsGaloisGroup G F E]
    (hO : ∀ g : G,g • (𝒪[E] : Subring E) = 𝒪[E])
    (σ : G) (hσ : ∀ g : G,g ∈ Subgroup.zpowers σ) :
    Rep.FiniteCyclicGroup.herbrandQuotient (integerUnitsRep hO) σ = 1 := by
  letI := integerUnitsMulDistribMulAction hO
  obtain ⟨H,hf,hs,he⟩ := exists_small F hO σ hσ
  letI := hf
  exact criterion σ H hs he

end NFLocal
