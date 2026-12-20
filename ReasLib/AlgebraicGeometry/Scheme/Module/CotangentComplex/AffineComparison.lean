/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AffineRestriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.CotangentComplex
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.Homology
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.ChangeOfRings.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import Mathlib.Algebra.Homology.Additive

/-!
# Section rings for affine comparison of cotangent complexes

For a scheme morphism `f : X ⟶ Y` and opens `U ⊆ f⁻¹(V)`, this file constructs
the ring map from `Γ(Y, V)` to the sections of the inverse image of the structure
sheaf of `Y` on `U`. The map is obtained by applying the unit of the
inverse-image–direct-image adjunction and then restricting to `U`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape
open HomologicalComplex Opposite TopCat.Sheaf
open SheafOfModules.RingedSite.CotangentComplex
open SheafOfModules.RingedSite.CotangentComplex.Homology
open AlgebraicGeometry.tilde.ChangeOfRings
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.CotangentComplex

/-- The canonical ring map `Γ(Y, V) →+* (f⁻¹ O_Y)(U)` induced by the unit of
pullback-pushforward adjunction and restriction along `U ≤ f⁻¹(V)`. -/
private noncomputable def inverseImageSectionsMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U : X.Opens} {V : Y.Opens} (e : U ≤ f ⁻¹ᵁ V) :
    Γ(Y, V) →+*
      ((pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf).obj.obj (op U) :=
  ((((pullbackPushforwardAdjunction CommRingCat.{u} f.toShHom.hom.base).unit.app
          Y.sheaf).hom.app (op V) ≫
      ((pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf).obj.map
        (homOfLE e).op).hom)

end AlgebraicGeometry.Scheme.Hom.CotangentComplex
