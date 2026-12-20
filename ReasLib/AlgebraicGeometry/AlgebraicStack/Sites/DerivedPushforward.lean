/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.CocontinuousPushforward
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Inclusion
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.CategoryTheory.Sites.Pushforward.SmallSectionsRing
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.AlgebraicGeometry.RingedSite.Module.LowerShriek
public import ReasLib.CategoryTheory.Functor.Derived.Exact
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value.Explicit
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Square
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.GlobalSections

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

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

variable [UnivLE.{u + 1, z}]

/-- Pointwise right Kan extensions along `(toFunctor φ).op` exist on abelian
presheaves of universe `z`. -/
instance toFunctor.op_hasPointwiseRightKanExtension_addCommGrpCat (φ : X ⟶ Y)
    (P : X.totalᵒᵖ ⥤ AddCommGrpCat.{z}) :
    (toFunctor φ).op.HasPointwiseRightKanExtension P :=
  have : UnivLE.{u, z} := UnivLE.trans.{u, u + 1, z}
  fun y ↦
    ((hasLimitsOfSizeOfUnivLE.{z, z, u, u + 1} AddCommGrpCat.{z}).has_limits_of_shape
      _).has_limit (StructuredArrow.proj y _ ⋙ P)

end AlgebraicGeometry.AlgebraicStack
