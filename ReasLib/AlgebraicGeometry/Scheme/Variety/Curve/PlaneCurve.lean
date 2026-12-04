/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hypersurface
public import ReasLib.AlgebraicGeometry.Scheme.Gorenstein
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.ArithmeticGenus

/-!
# Projective hypersurfaces and curves

This module re-exports curves over a field and the description of projective
hypersurfaces by homogeneous equations on the standard coordinate charts.
It also brings into scope Gorenstein schemes and the imports used for the
study of arithmetic genus of curves.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpace.ClosedSubscheme
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
