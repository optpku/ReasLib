/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GlobalSections.UniversallyInjective
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Lemma 69.16.5: In Situation 69.16.1, the absolute canonical morphism
X ⟶ Spec Γ(X, 𝒪_X) is universally injective. -/

#check (AlgebraicGeometry.AlgebraicSpace.specMapSpecZ :
  ∀ {R R' : CommRingCat.{u}} (φ : R ⟶ R'),
    ofOver (overSpecZ (Spec R')) ⟶ ofOver (overSpecZ (Spec R)))

#check (AlgebraicGeometry.AlgebraicSpace.specMapSpecZ_eq :
  ∀ {R R' : CommRingCat.{u}} (φ : R ⟶ R'),
    specMapSpecZ φ = ofOverMap (Over.homMk (Spec.map φ) (specMap_w φ)))

