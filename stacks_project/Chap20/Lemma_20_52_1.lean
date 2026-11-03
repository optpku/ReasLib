/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.FiniteProjective
import StacksCheckRecall

@[expose] public section

/- Lemma 20.52.1 (0FPF): global sections induce an equivalence from finite-free-retract
module sheaves to finite projective modules over the global-sections ring. -/

-- The equivalence, its two functors, and the objectwise global-sections result are reusable
-- independently of the typeclass-facing statement.

