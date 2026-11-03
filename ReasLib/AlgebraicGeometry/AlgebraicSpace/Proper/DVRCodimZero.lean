/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper.ValuativeCriterion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion.DVR.CodimZero

/-!
# Noetherian DVR valuative criterion for properness

For a quasi-separated finite-type morphism into a locally Noetherian algebraic
space, properness is equivalent to unique lifting for DVR valuative squares,
even when testing only squares whose generic image has codimension zero.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Proper

end Proper

end AlgebraicGeometry.AlgebraicSpace
