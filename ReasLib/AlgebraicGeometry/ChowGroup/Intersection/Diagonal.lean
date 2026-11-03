/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Restriction
public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.NormalSheaf
public import ReasLib.AlgebraicGeometry.ChowGroup.ExteriorProduct
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Cycle
public import ReasLib.AlgebraicGeometry.Scheme.Module.Normal.Duality
public import ReasLib.RingTheory.CohenMacaulay.Ring
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-!
# Diagonal intersection products

The intersection product of Chow classes over a field is the cap of their exterior product
by the Gysin class of the diagonal. Proper intersections that are Cohen–Macaulay at their
expected-dimensional points have the associated cycle class of the scheme-theoretic intersection.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
open AlgebraicGeometry.Scheme.Modules 

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

variable {k : Type u} [Field k]

/-- The diagonal morphism of a scheme over a field, as a morphism in `Over (Spec k)`. -/
noncomputable abbrev diagonal (X : SchemeOverField k) : X ⟶ X ⨯ X :=
  prod.lift (𝟙 X) (𝟙 X)

/-- The Over-hom used by `diagonalGysinClass` is the categorical diagonal. -/
theorem diagonalGysinClass_overHom (X : SchemeOverField k) :
    overHom X.hom (X ⨯ X).hom (diagonal X).left (Over.w (diagonal X)) =
      diagonal X := by
  apply Over.OverMorphism.ext
  rfl

end AlgebraicGeometry.ChowGroup
