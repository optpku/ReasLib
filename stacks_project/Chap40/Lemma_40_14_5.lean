/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidScheme.AffineOpen.Thickening

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

/- Lemma 40.14.5: Given finitely many points of a locally Noetherian groupoid scheme whose
orbits consist of generic points of irreducible components, there is an invariant affine
closed thickening through those points inside an invariant affine open, with finite locally
free restricted source and target maps. -/

