/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Leray
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections
public import ReasLib.CategoryTheory.Abelian.Injective.Resolution.ExactMap
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Restriction on small étale sites

Base change along a scheme morphism carries the chosen terminal object of the
target's small étale site to a terminal object on the source. This module
also shows that restriction of abelian étale sheaves preserves finite
colimits when the continuous direct image is a right adjoint. The proof
identifies the two inverse image constructions by uniqueness of left adjoints.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- Base change carries the chosen terminal étale object to the terminal étale object. -/
def smallEtalePullback_obj_terminal {X Z : Scheme.{u}} (i : Z ⟶ X)
    [HasTerminal X.Etale] [HasTerminal Z.Etale] :
    (smallEtalePullback i).obj (terminal X.Etale) ≅ terminal Z.Etale := by
  letI : MorphismProperty.ContainsIdentities (@AlgebraicGeometry.Etale :
      MorphismProperty Scheme.{u}) :=
    ⟨fun Y => (inferInstance : AlgebraicGeometry.Etale (𝟙 Y))⟩
  let identityIsTerminal (Y : Scheme.{u}) : IsTerminal (globalEtale Y) :=
    MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale) Y
  exact (smallEtalePullback i).mapIso
      ((terminalIsTerminal (C := X.Etale)).uniqueUpToIso (identityIsTerminal X)) ≪≫
    globalEtalePullbackIso i ≪≫
    (identityIsTerminal Z).uniqueUpToIso (terminalIsTerminal (C := Z.Etale))

/-- Restriction of abelian étale sheaves preserves finite colimits. -/
instance etaleAbelianRestriction_preservesFiniteColimits {X Z : Scheme.{u}} (i : Z ⟶ X)
    [((smallEtalePullback i).sheafPushforwardContinuous AddCommGrpCat.{u}
        X.smallEtaleTopology Z.smallEtaleTopology).IsRightAdjoint] :
    PreservesFiniteColimits ((smallEtalePullback i).sheafPullback AddCommGrpCat.{u}
      X.smallEtaleTopology Z.smallEtaleTopology) :=
  preservesFiniteColimits_of_natIso
    ((abelianAdjunctionDirectImage i).leftAdjointUniq
      (Adjunction.ofIsRightAdjoint
        ((smallEtalePullback i).sheafPushforwardContinuous AddCommGrpCat.{u}
          X.smallEtaleTopology Z.smallEtaleTopology)))

section Cohomology

variable {X Z : Scheme.{u}} (i : Z ⟶ X)
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [Abelian (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasInjectiveResolutions (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasTerminal X.Etale]
variable [(siteAbelianSectionsFunctor X.smallEtaleTopology (terminal X.Etale)).Additive]
variable [HasSheafify Z.smallEtaleTopology AddCommGrpCat.{u}]
variable [Abelian (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasTerminal Z.Etale]
variable [(siteAbelianSectionsFunctor Z.smallEtaleTopology (terminal Z.Etale)).Additive]
variable [((smallEtalePullback i).sheafPushforwardContinuous AddCommGrpCat.{u}
    X.smallEtaleTopology Z.smallEtaleTopology).IsRightAdjoint]

end Cohomology

end AlgebraicGeometry.Scheme.Etale
