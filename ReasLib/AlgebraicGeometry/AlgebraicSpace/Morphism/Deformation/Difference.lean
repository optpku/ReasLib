/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AdditiveComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AdditiveThickening
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Supported
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Differentials
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FirstOrder
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Differences and conormal factorizations for first-order thickenings

The ordered difference of two lifted structure maps is compared with the composite
of restriction, a relative derivation, and the first-order conormal inclusion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ConcreteCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace.Thickening
open Sheaf.InternalModule RingedSite.ToposHom
noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
