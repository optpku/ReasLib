/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap67.Lemma_67_17_2_SchemeTheoreticDensity

/-!
# Scheme-theoretic density of open immersions of algebraic spaces

An open immersion of algebraic spaces is scheme-theoretically dense when it
satisfies the étale-local tests of Lemma 67.17.2: every étale preimage
inclusion is scheme-theoretically dominant, equivalently some surjective étale
scheme atlas has this property.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

#check (AlgebraicGeometry.AlgebraicSpace.IsSchemeTheoreticallyDense :
  ∀ {S : Scheme.{u}} {X U : AlgebraicSpace S} (ι : U ⟶ X) [IsOpenImmersion ι], Prop)

end AlgebraicGeometry.AlgebraicSpace
