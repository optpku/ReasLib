/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DifferentialGradedAlgebra
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Monoidal
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Naturality
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Additive
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Restriction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Coefficient sheafed squares for derived de Rham cup products

`coefficientSheafedSquare` sends a commutative square of schemes to a commutative
square of their underlying sheafed spaces. This supplies the square of coefficient
spaces used with derived direct images and their monoidal structure.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open RingedSite.Hom
open RingedSite.Hom.ModuleSections

-- Pin the existing coefficient-module derived category used by ModuleDerived and Qh.

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.DerivedPushforward

variable {X Y S T : Scheme.{u}} (f : X ⟶ Y) (p : X ⟶ S)
  (q : Y ⟶ T) (h : S ⟶ T) (sq : CommSq f p q h)

/-- The commutative square of coefficient sheafed spaces induced by a square of schemes. -/
noncomputable abbrev coefficientSheafedSquare :
    CommSq f.toLRSHom.toShHom p.toLRSHom.toShHom
      q.toLRSHom.toShHom h.toLRSHom.toShHom :=
  sq.map (Scheme.forgetToLocallyRingedSpace ⋙
    LocallyRingedSpace.forgetToSheafedSpace)

end AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
