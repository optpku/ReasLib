/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.OverField.CompleteLocalRing

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- 33.21.1.1: the completed local ring at a point of a locally Noetherian
scheme over a field is a quotient of a finite-variable formal power series ring
over its residue field, compatibly with the residue-field map. -/

