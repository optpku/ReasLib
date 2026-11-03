/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Fppf.DirectImageLift
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Derived enlargement of fppf module coefficients

Enlarging both coefficients and section carriers is exact, and therefore acts
on unbounded derived categories using their standard presentations.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} (X : GroupoidsOver S)

end AlgebraicGeometry.GroupoidsOver
