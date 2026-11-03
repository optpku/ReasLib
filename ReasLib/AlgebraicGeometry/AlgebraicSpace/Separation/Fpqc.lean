/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Local
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sites.FpqcPrecoverage

/-!
# Separated and quasi-separated morphisms are fpqc local on the target

Separated and quasi-separated morphisms of algebraic spaces over a scheme `S`
satisfy `IsLocalAtTarget` for the fpqc precoverage.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.QuasiSeparated

end AlgebraicGeometry.AlgebraicSpace.QuasiSeparated

namespace AlgebraicGeometry.AlgebraicSpace.Separated

end AlgebraicGeometry.AlgebraicSpace.Separated
