/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationInclusion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtalePrecoverage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Big
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafAdjunction
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Sites.LeftExact
public import ReasLib.CategoryTheory.Sites.Pullback.FiniteConnectedLimits
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.Continuous

/-!
# Étale relocalization of algebraic spaces

The functor `i_f` sends an étale scheme over an algebraic space `Y` to the same
object of `Over X` along a morphism `f : Y ⟶ X`. Inverse image of abelian
sheaves is precomposition with this functor. The spaces-étale relocalization
functor similarly gives restriction as the inverse image of a geometric morphism
and admits a lower-shriek left adjoint.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

universe u w

namespace AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig

end AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig

namespace AlgebraicGeometry.AlgebraicSpace

namespace Etale
namespace SpacesToBig

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- The relocalization functor from the spaces-étale site of `Y` to the big
étale slice site over `X`. -/
abbrev relocalizationFunctor (f : Y ⟶ X) : spacesEtaleSite Y ⥤ Over X :=
  MorphismProperty.Over.forget (@Etale S) ⊤ Y ⋙ Over.map f

/-- Relocalization sends `j : U ⟶ Y` to `j ≫ f : U ⟶ X`. -/
theorem relocalizationFunctor_obj_hom (f : Y ⟶ X) (U : spacesEtaleSite Y) :
    ((relocalizationFunctor f).obj U).hom = U.hom ≫ f := rfl

/-- The opposite relocalization functor admits pointwise left Kan extensions
with coefficients in a universe containing its comma categories. -/
instance relocalizationFunctor_op_hasPointwiseLeftKanExtension
    [UnivLE.{u + 1, w}] (f : Y ⟶ X) (P : (spacesEtaleSite Y)ᵒᵖ ⥤ Type w) :
    (relocalizationFunctor f).op.HasPointwiseLeftKanExtension P :=
  fun _ ↦ inferInstance

/-- The opposite relocalization functor admits left Kan extensions
with coefficients in a universe containing its comma categories. -/
instance relocalizationFunctor_op_hasLeftKanExtension
    [UnivLE.{u + 1, w}] (f : Y ⟶ X) (P : (spacesEtaleSite Y)ᵒᵖ ⥤ Type w) :
    (relocalizationFunctor f).op.HasLeftKanExtension P := inferInstance

/-- The opposite relocalization functor admits pointwise right Kan extensions
with coefficients in a universe containing its comma categories. -/
instance relocalizationFunctor_op_hasPointwiseRightKanExtension
    [UnivLE.{u + 1, w}] (f : Y ⟶ X) (P : (spacesEtaleSite Y)ᵒᵖ ⥤ Type w) :
    (relocalizationFunctor f).op.HasPointwiseRightKanExtension P :=
  fun _ ↦ inferInstance

end SpacesToBig
end Etale

end AlgebraicGeometry.AlgebraicSpace

end
