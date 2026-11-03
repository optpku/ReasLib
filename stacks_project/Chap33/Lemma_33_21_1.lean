/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.OverField.CompleteLocalRing.Counterexample

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/-!
# Lemma 33.21.1 compatibility entry point

The completed-local-ring presentation API over a field is owned by
`ReasLib.AlgebraicGeometry.Scheme.OverField.CompleteLocalRing`.
-/

/- Lemma 33.21.1 (1): the completed local ring at a point of a locally Noetherian
scheme over a field is a quotient of a finite-variable formal power series ring
over its residue field, compatibly with the residue-field map. -/

/- Lemma 33.21.1 (2): in general, a completed-stalk presentation need not be
compatible with the base-field algebra structure. -/

/- Lemma 33.21.1 (3): if the residue field at the point is separable over the
base field, the presentation may be chosen as a base-field algebra
equivalence. -/

