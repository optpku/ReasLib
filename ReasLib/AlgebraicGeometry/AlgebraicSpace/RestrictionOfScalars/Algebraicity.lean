/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.HomSmall
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import Mathlib.Logic.Small.Basic

/-!
# Algebraicity of restriction of scalars

Restriction-of-scalars pairs admit a model in the base universe. When the
morphism to the base is finite locally free, this model is an algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars

namespace Pair

/-- Restriction-of-scalars pairs over a test scheme form a small type. -/
theorem small {S : Scheme.{u}} {X Z B : AlgebraicSpace S} (f : X ⟶ Z)
    (g : Z ⟶ B) (T : Over S) : Small.{u} (Pair f g T) :=
  small_map sigmaEquiv

/-- A model in the base universe for the type of restriction-of-scalars pairs. -/
def smallType {S : Scheme.{u}} {X Z B : AlgebraicSpace S} (f : X ⟶ Z)
    (g : Z ⟶ B) (T : Over S) : Type u :=
  @Shrink.{u} (Pair f g T) (small f g T)

/-- Restriction-of-scalars pairs are equivalent to their small model. -/
def smallEquiv {S : Scheme.{u}} {X Z B : AlgebraicSpace S} (f : X ⟶ Z)
    (g : Z ⟶ B) (T : Over S) : Pair f g T ≃ smallType f g T :=
  @equivShrink.{u} (Pair f g T) (small f g T)

end Pair

end AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars
