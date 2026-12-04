/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic

/-!
# The multiplicative group scheme and algebraic schemes

This module re-exports the multiplicative group scheme constructed from the
Laurent polynomial Hopf algebra, its base changes, and its functor of points
given by units in global sections. It also re-exports the finite-type and
locally finite-type predicates for schemes over a field.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
