/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.Curve.GenusBounds
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Curve

/- Exercise 111.63.4: for curves, properness is equivalent to projectivity, and
the genus is the degree-one cohomology dimension of the structure sheaf. Thus,
over an algebraically closed field `k`, if `Y` is a smooth proper curve whose
cohomological genus is `10`, then any smooth proper curve `X` admitting a
nonconstant morphism `f : X ⟶ Y` that is not an isomorphism has cohomological
genus at least `10`. -/

end AlgebraicGeometry.Curve
