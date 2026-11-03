/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Structure
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Structure
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TopologicalSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Definition 66.12.5 (1): an algebraic space structure on a closed subset `Z` of `Points X` is a
closed subspace `Z'` of `X` with `Z'.pointsSet` equal to `Z`. -/

/- Definition 66.12.5 (2): the reduced induced algebraic space structure on `Z` is the one
constructed in Lemma 66.12.3. -/

/- Definition 66.12.5 (3): the reduction `X_red` of `X` is the reduced induced algebraic space
structure on `Points X`. -/

end AlgebraicGeometry.AlgebraicSpace
