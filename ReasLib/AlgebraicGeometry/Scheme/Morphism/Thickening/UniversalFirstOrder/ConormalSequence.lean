/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.UniversalFirstOrder.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.UniversalFirstOrder.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Differentials

/-!
# Conormal sequences for universal first-order thickenings

The conormal map associated to a universal first-order thickening is transported across the
canonical comparison of pullbacks. It forms a right-exact sequence with the comparison on
relative differentials.
-/

@[expose] public section

open CategoryTheory
open scoped RelativeDerivation
open AlgebraicGeometry.Scheme.Modules

noncomputable section

universe u

namespace AlgebraicGeometry.Thickening.IsUniversalFirstOrder.Differentials

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Thickening.IsUniversalFirstOrder.Differentials
