/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Relocalization
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.CategoryTheory.Sites.Topos.Continuous

/-! # Identity-base relocalization of étale sites

The inclusion of the spaces-étale site into the big étale slice is fully faithful
and induces a site morphism whose geometric morphism retracts relocalization.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

universe u w

namespace AlgebraicGeometry.AlgebraicSpace

namespace Etale
namespace SmallToBig

variable {S : Scheme.{u}}

end SmallToBig

namespace SpacesToBig

section Identity

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

/-- The identity-base relocalization is canonically isomorphic to the inclusion
of the spaces-étale site into the big étale slice. -/
def relocalizationFunctor_id_iso :
    relocalizationFunctor (𝟙 X) ≅ MorphismProperty.Over.forget (@Etale S) ⊤ X :=
  Functor.isoWhiskerLeft (MorphismProperty.Over.forget (@Etale S) ⊤ X) (Over.mapId X) ≪≫
    Functor.rightUnitor (MorphismProperty.Over.forget (@Etale S) ⊤ X)

/-- The identity-base relocalization is full. -/
instance relocalizationFunctor_id_full :
    (relocalizationFunctor (𝟙 X)).Full := by
  let : (MorphismProperty.Over.forget (@Etale S) ⊤ X).Full :=
    (MorphismProperty.Comma.forgetFullyFaithful
      (Functor.id (AlgebraicSpace S)) (Functor.fromPUnit.{0} X) (@Etale S)).full
  exact Functor.Full.of_iso (relocalizationFunctor_id_iso X).symm

/-- The identity-base relocalization is faithful. -/
instance relocalizationFunctor_id_faithful :
    (relocalizationFunctor (𝟙 X)).Faithful := by
  let : (MorphismProperty.Over.forget (@Etale S) ⊤ X).Faithful :=
    (MorphismProperty.Comma.forgetFullyFaithful
      (Functor.id (AlgebraicSpace S)) (Functor.fromPUnit.{0} X) (@Etale S)).faithful
  exact Functor.Faithful.of_iso (relocalizationFunctor_id_iso X).symm

end Identity

end SpacesToBig

end Etale
end AlgebraicGeometry.AlgebraicSpace
