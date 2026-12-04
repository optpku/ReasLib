/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero.Constant
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Curve.Extension
public import Mathlib.AlgebraicGeometry.Properties

/-!
# Extension by zero for reduced curves

This module re-exports the étale extension-by-zero setup for constant
coefficients and the vanishing and finiteness predicates for étale cohomology
of curves. It also makes the scheme properties used to formulate reducedness
available.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.CurveCohomology

end AlgebraicGeometry.Scheme.Etale.CurveCohomology
