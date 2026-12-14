/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupScheme.AbelianVariety.Dimension
public import ReasLib.AlgebraicGeometry.GroupScheme.AbelianVariety.Cube
public import ReasLib.AlgebraicGeometry.GroupScheme.MulBy
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Power
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic

/-!
# Degrees of multiplication maps on abelian varieties
-/

@[expose] public section

open CategoryTheory
open scoped AbelianVariety

universe u

namespace AlgebraicGeometry.AbelianVariety

variable {k : Type u} [Field k]

end AlgebraicGeometry.AbelianVariety
