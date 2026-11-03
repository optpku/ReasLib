/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupScheme.AbelianVariety.Degree
public import ReasLib.AlgebraicGeometry.GroupScheme.RationalPoints
public import ReasLib.AlgebraicGeometry.GroupScheme.Torsion

/-!
# Surjective multiplication maps on abelian varieties
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AbelianVariety CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry.AbelianVariety

variable {k : Type u} [Field k]

variable (A : SchemeOverField k) [GrpObj A] [AbelianVariety A]

end AlgebraicGeometry.AbelianVariety
