/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent.Triangulated
import StacksCheckRecall

@[expose] public section

/- Lemma 20.47.4: fixed-degree pseudo-coherence satisfies the shifted two-out-of-three
property for distinguished triangles.  The reusable statements live in the ringed-space
facade, backed by the bundled ringed-site owner. -/

-- Shift transport and the canonical fixed-bound object property are the reusable glue.

