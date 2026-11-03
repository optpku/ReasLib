/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleFromScheme

/-!
# Permanence of étale morphisms from schemes to an algebraic space

Étale morphisms from schemes to an algebraic space are stable under composition with étale
scheme maps, cancel in commuting triangles, and descend along surjective étale scheme maps.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry MorphismProperty

/- Lemma 66.16.1 (1): let `S` be a scheme, let `X` be an algebraic space over `S`, and let
`U`, `U'` be schemes over `S`. If `f : U ⟶ U'` is étale and `φ' : U' ⟶ X` is étale, then
the composition `U ⟶ X` is étale. -/

/- Lemma 66.16.1 (2): let `S` be a scheme, let `X` be an algebraic space over `S`, and let
`U`, `U'` be schemes over `S`. If `φ : U ⟶ X` and `φ' : U' ⟶ X` are étale and
`f : U ⟶ U'` is a morphism of schemes over `S` with `φ = φ' ∘ f`, then `f` is étale. -/

/- Lemma 66.16.1 (3): let `S` be a scheme, let `X` be an algebraic space over `S`, and let
`U`, `U'` be schemes over `S`. If `f : U ⟶ U'` is a surjective étale morphism of schemes and
`φ' : U' ⟶ X` is a morphism such that `φ' ∘ f` is étale, then `φ'` is étale. -/

