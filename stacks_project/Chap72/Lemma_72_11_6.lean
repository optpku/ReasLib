/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Geometrically.Reduced.BaseChange
import StacksCheckRecall

/-!
# Geometric reducedness after field extension

Geometric reducedness of an algebraic space over a field is invariant under
extension of the ground field, both at a point and globally.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CommRingCat
open AlgebraicGeometry.FieldExtension (specMap)

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 72.11.6 (1): Geometric reducedness at a point is invariant under a
field extension at any point lying over it. -/

/- Lemma 72.11.6 (2): Geometric reducedness over the ground field is invariant
under field extension. -/

end AlgebraicGeometry.AlgebraicSpace
