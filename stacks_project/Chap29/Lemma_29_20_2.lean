/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.ClosedPoint
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 29.20.2: an algebraic residue-field extension makes a point closed in its fibre. -/

/- If the image point is also closed, then the original point is closed. -/

