/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.FiniteType
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 17.13.3 (01C4): a closed embedding with locally surjective structure-sheaf map
preserves and reflects finite type under module pushforward. -/

/- Reflection uses only the induced-topology hypothesis; the closed-immersion class remains a
convenient stronger specialization. -/

