/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalCohomology.Gorenstein
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped ENat

universe u

namespace Module.LocalCohomology

/- Lemma 51.11.5 (1): for a Gorenstein Noetherian local ring and a finite module,
the local cohomology supported on `V(I)` is finite in every natural degree below
the extended-valued local-cohomology cutoff, including an infinite cutoff. -/

/- Lemma 51.11.5 (2): for a Gorenstein Noetherian local ring and a finite module,
the local cohomology supported on `V(I)` is not finite in the natural degree `s`
realizing the local-cohomology cutoff. -/

end Module.LocalCohomology
