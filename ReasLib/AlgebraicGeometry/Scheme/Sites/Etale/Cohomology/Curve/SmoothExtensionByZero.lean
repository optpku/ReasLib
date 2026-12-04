/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero.Constant
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Curve.Constant
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Curve.DenseOpen

/-!
# Extension by zero for smooth curves

This module re-exports the étale cohomology setup for constant coefficients
on smooth curves and the extension-by-zero setup for open immersions. The
dense-open and constant-coefficient imports share the curve vanishing and
finiteness predicates.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.CurveCohomology

end AlgebraicGeometry.Scheme.Etale.CurveCohomology
