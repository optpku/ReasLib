/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeOver
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CostructuredArrow
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Resize.Basic

/-!
# Base-change pair categories of primed algebraic spaces

Finite-type families whose base scheme maps to an algebraic space form a
costructured-arrow category. Its two projections give a categorical pullback
square. The same construction applies to finite-presentation, flat, proper families.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open CategoricalPullback

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces

namespace FtGroupoidsOver

end FtGroupoidsOver

namespace FpFlatProperGroupoidsOver

end FpFlatProperGroupoidsOver

end AlgebraicGeometry.AlgebraicSpace.Spaces
