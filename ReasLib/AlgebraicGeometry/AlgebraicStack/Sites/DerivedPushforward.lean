/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.CocontinuousPushforward
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.DerivedComparison

/-!
# Right Kan extensions for pushforward on algebraic stack sites

For a morphism of categories fibred in groupoids over a scheme, this module
supplies the pointwise right Kan extension of an abelian presheaf along the
opposite of the induced functor on total categories. This is the presheaf-level
construction used in pushforward. The coefficient universe must be large enough
for the limits that compute the extension at each object.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.GroupoidsOver FiberedCategoryOver.Groupoids
open RingedSite.Cocontinuous RingedSite.Hom
open scoped Bicategory

noncomputable section

universe u z

namespace AlgebraicGeometry.AlgebraicStack

/-- A bound on the successor universe also bounds the original universe. -/
private instance coefficientUniverseBound [UnivLE.{u + 1, z}] : UnivLE.{u, z} :=
  UnivLE.trans.{u, u + 1, z}

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

variable [UnivLE.{u + 1, z}]

/-- Pointwise right Kan extensions along `(toFunctor φ).op` exist on abelian
presheaves of universe `z`. -/
instance toFunctor.op_hasPointwiseRightKanExtension_addCommGrpCat (φ : X ⟶ Y)
    (P : X.totalᵒᵖ ⥤ AddCommGrpCat.{z}) :
    (toFunctor φ).op.HasPointwiseRightKanExtension P :=
  fun y ↦
    ((hasLimitsOfSizeOfUnivLE.{z, z, u, u + 1} AddCommGrpCat.{z}).has_limits_of_shape
      _).has_limit (StructuredArrow.proj y _ ⋙ P)

end AlgebraicGeometry.AlgebraicStack
