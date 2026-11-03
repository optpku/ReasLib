/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.HodgeCupProduct

/-!
# Elementwise Hodge cup products

The morphism-level Hodge cup product on coefficient-module cohomology induces an elementwise
product of classes, after transporting the sum of natural cohomological degrees along the
canonical integer cast.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open DerivedCategory.DerivedTensor.Right.Monoidal Functor.RightDerived.Homotopy
open scoped DerivedTensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.DeRham
