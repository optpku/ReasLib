/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentComplex.FibreProduct
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace.Cotangent
open AlgebraicGeometry.AlgebraicSpace.Cotangent.FibreProduct

universe u

/- 92.28.0.1: For arbitrary morphisms X ⟶ B and Y ⟶ B of algebraic spaces over
S, the two transitivity triangles on W = X ×_B Y extend to the commuting
fibre-product diagram. Its upper-right object is the cone of the sum of the
canonical first maps. Compatible completion and connecting arrows make both
the top row and the right column distinguished. -/

