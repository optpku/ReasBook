/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Proposition_20_19_Idele
public import Mathlib.NumberTheory.NumberField.Completion.LiesOverInstances
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

open scoped NumberField
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

structure IdeleExtension (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] where

  finiteComponent : ∀ (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L)),
    q.asIdeal.LiesOver p.asIdeal → p.adicCompletion K →+* q.adicCompletion L

  finiteComponent_integral : ∀ (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
    (hq : q.asIdeal.LiesOver p.asIdeal) (b : p.adicCompletion K),
    Valued.v (finiteComponent p q hq b) ≤ 1 ↔ Valued.v b ≤ 1

  toMonoidHom : IdeleGroup K →* IdeleGroup L

  injective_toMonoidHom : Function.Injective toMonoidHom

  finiteComponent_coherence : ∀ (β : IdeleGroup K) (p : HeightOneSpectrum (𝓞 K))
    (q : HeightOneSpectrum (𝓞 L)) (hq : q.asIdeal.LiesOver p.asIdeal),
    (((toMonoidHom β : IdeleGroup L) : AdeleRing (𝓞 L) L)).2 q =
      finiteComponent p q hq
        ((((β : IdeleGroup K) : AdeleRing (𝓞 K) K)).2 p : p.adicCompletion K)

  infiniteComponent_coherence : ∀ (β : IdeleGroup K) (v : InfinitePlace K) (w : InfinitePlace L)
    [w.1.LiesOver v.1],
    (((toMonoidHom β : IdeleGroup L) : AdeleRing (𝓞 L) L)).1 w =
      NumberField.LiesOver.completionMap (v := v) (w := w)
        ((((β : IdeleGroup K) : AdeleRing (𝓞 K) K)).1 v : v.Completion)

namespace IdeleExtension

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

end IdeleExtension

end NumberField
