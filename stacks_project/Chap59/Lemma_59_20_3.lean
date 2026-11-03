/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Cohomology.BigSmall
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

/-!
Lemma 59.20.3 compares cohomology on the big site `(Sch / S)_τ` with the
cohomology of the canonical restriction to the small Zariski or etale site of
`S`.  The restriction is represented by the continuous direct-image functor
attached to the corresponding small-to-big relocalization functor.
-/

/- Lemma 59.20.3 (1): cohomology on the big Zariski site agrees with the
cohomology of the restriction to the small Zariski site. -/

/- Lemma 59.20.3 (2): cohomology on the big etale site agrees with the
cohomology of the restriction to the small etale site. -/

