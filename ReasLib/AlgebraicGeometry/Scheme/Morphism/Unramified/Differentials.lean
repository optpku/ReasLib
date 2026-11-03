/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic

/-!
# Unramified morphisms and relative differentials

This file characterizes formal unramifiedness, unramifiedness, and G-unramifiedness in terms of
the vanishing of the sheaf of relative differentials.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom.Conormal.Differentials

variable {Z X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom.Conormal.Differentials
