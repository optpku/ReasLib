/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.QuadricCone

/-!
# The punctured affine quadratic cone

This module records the vertex `(x, y, z)`, the punctured open `U = C \ {(x, y, z)}`,
the standard affine charts `D(x)` and `D(y)`, and the ruling invertible sheaf on `U`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open CategoryTheory.MonoidalCategory
open Scheme.Modules

noncomputable section

universe u

namespace AlgebraicGeometry.QuadricCone

/-- The vertex ideal `(x, y, z)` of the affine quadratic cone. -/
def vertexIdeal (k : Type u) [CommRing k] : Ideal (coordinateRing k) :=
  Ideal.span {coord k 0, coord k 1, coord k 2}

/-- The basic open `D(x)` on the affine quadratic cone. -/
def chartX (k : Type u) [CommRing k] : (scheme k).Opens :=
  (scheme k).basicOpen ((ΓSpecIso (CommRingCat.of (coordinateRing k))).inv (coord k 0))

/-- The basic open `D(y)` on the affine quadratic cone. -/
def chartY (k : Type u) [CommRing k] : (scheme k).Opens :=
  (scheme k).basicOpen ((ΓSpecIso (CommRingCat.of (coordinateRing k))).inv (coord k 1))

end AlgebraicGeometry.QuadricCone
