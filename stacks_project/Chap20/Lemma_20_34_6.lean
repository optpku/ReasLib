/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.Localization
import StacksCheckRecall

@[expose] public section

/- Lemma 20.34.6 (0G72): the localization triangle for a closed subset and its open complement
is owned by the bundled module-level API.  For a raw closed set `Z` with `hZ : IsClosed Z`, use
the bundled object `Closeds.mk Z hZ`; the owner then exposes the closed-support term, the
open-complement term, both canonical maps, the functorial boundary predicate, and the
objectwise distinguished-triangle statement. -/

