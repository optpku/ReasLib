/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.ComposableArrows.Three
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.LowerShriek.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Restriction.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.MayerVietoris
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Adjunction
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Equiv

/-! # Mayer–Vietoris Hom and Ext maps for derived modules on algebraic spaces

The derived lower-shriek triangle gives a connecting map from degree negative
one Ext on the overlap to global Hom. Together with restriction and the signed
overlap difference, it forms an exact segment of abelian groups.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {U X : AlgebraicSpace S}

open CategoryTheory.Preadditive CategoryTheory.Functor
open CategoryTheory.ComposableArrows
open scoped DerivedExt

variable {V : AlgebraicSpace S}
variable (j : U ⟶ X) [Etale j] (f : V ⟶ X) [Etale f]

end AlgebraicGeometry.AlgebraicSpace.Modules
