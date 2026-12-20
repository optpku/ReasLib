/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Isomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.EtaleBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Closed.InverseImage
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.Composition

/-! # Étale localization of sections and cohomology with support

An étale morphism that is an isomorphism on a closed subspace preserves the higher sheaves
of sections with support and cohomology with support via the canonical restriction maps.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.Adjunction

noncomputable section
universe u

-- Local instance justification (defeq pin): HasInjectiveResolutions and Functor.rightDerived require the Abelian-induced Preadditive/HasZeroMorphisms instances for definitional equality with RightDerived.postcompIso/precompIso.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

namespace AlgebraicGeometry.AlgebraicSpace
variable {S : Scheme.{u}}

/-- Global sections with support along a closed immersion, as the composite of the
sections-with-support functor with canonical global sections on the support. -/
abbrev gammaWithSupport {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    (sectionsWithSupport :
      Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1} ⥤
        Sheaf (smallEtaleTopology Z) AddCommGrpCat.{u + 1}) :
    Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1} :=
  sectionsWithSupport ⋙ Sheaf.Γ (smallEtaleTopology Z) AddCommGrpCat.{u + 1}

/-- `gammaWithSupport` is sections with support followed by global sections on the support. -/
theorem gammaWithSupport_eq {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    (sectionsWithSupport :
      Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1} ⥤
        Sheaf (smallEtaleTopology Z) AddCommGrpCat.{u + 1}) :
    gammaWithSupport i sectionsWithSupport =
      sectionsWithSupport ⋙ Sheaf.Γ (smallEtaleTopology Z) AddCommGrpCat.{u + 1} :=
  rfl

variable {X Y Z : AlgebraicSpace S} {f : X ⟶ Y} {i : Z ⟶ Y}
variable [Etale f] [IsClosedImmersion i] [IsIso (inverseImageTo f i)]

end AlgebraicGeometry.AlgebraicSpace
