/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectTensorComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.Shift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pushforward.Monoidal
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Functor
public import Mathlib.CategoryTheory.Localization.Prod

/-!
# Tensor comparisons for derived pullback

This module gathers tensor comparisons for ordinary inverse and direct image
of modules on algebraic spaces, tensor totalization, and the unit and tensor
maps for monoidal functors on cochain complexes. It also exports the modules
on the derived pullback–pushforward adjunction and localization of product
categories. A monoidal structure on the left adjoint yields a lax monoidal
structure on the right adjoint.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory ComplexShape ObjectProperty
open CategoryTheory.Pretriangulated

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
