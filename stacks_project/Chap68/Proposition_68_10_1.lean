/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.SchematicLocus.Reasonable
import StacksCheckRecall

/-!
# Dense schematic locus of reasonable algebraic spaces

If an algebraic space is reasonable, then it has a dense open subspace which is
a scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Proposition 68.10.1: Let `S` be a scheme. Let `X` be an algebraic space
over `S`. If `X` is reasonable, then there exists a dense open subspace of `X`
which is a scheme. -/

/- If `X` is reasonable, then the schematic locus of `X` is dense in `Points X`. -/

end AlgebraicGeometry.AlgebraicSpace
