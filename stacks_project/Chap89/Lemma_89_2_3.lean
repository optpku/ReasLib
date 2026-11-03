/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fiber.Dimension
import StacksCheckRecall

/-!
# Dimension of the special fibre over a Noetherian local domain
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 89.2.3. The special fibre has dimension at most the dimension of the
base minus one. The general decent, locally finite-type case is followed by
the modification, alteration, and unique generic-point preimage cases. -/

