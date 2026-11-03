/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Zero
import StacksCheckRecall

open CategoryTheory.Limits

universe u

/- Lemma 31.2.6: for a quasicoherent module `ℱ` on a locally Noetherian scheme `X`, `ℱ` is zero
if and only if its associated-point set is empty. -/

