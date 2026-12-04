/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Curve.Extension

/-!
# Torsion étale cohomology of curves

This module re-exports the curve cohomology results on vanishing for torsion
sheaves and finiteness for constructible coefficients. The exported bounds include
vanishing above degree one in the affine case and for primary torsion in the
characteristic of the base field.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.Sheaf

universe u

namespace AlgebraicGeometry.Scheme.Etale.CurveCohomology

end AlgebraicGeometry.Scheme.Etale.CurveCohomology
