/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Quotient
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology

variable {A : Type u} [CommRing A]

/- Lemma 47.11.6 (1): for a finitely generated ideal `I`, the canonical comparison
identifies degree-zero ideal-power-torsion cohomology of `M` with degree-zero
cohomology supported on `V(I)`. -/

/- Lemma 47.11.6 (2): if `M' = M ⧸ I.primaryComponent M`, then
degree-zero ideal-power-torsion cohomology of `M'` vanishes. -/

section NoetherianIdealTorsion

variable [IsNoetherianRing A]

/- Lemma 47.11.6 (3): for `p > 0`, quotienting `M` by its common degree-zero
local-cohomology submodule `I.primaryComponent M` does not change degree-`p`
ideal-power-torsion cohomology over a Noetherian ring. -/

/- Lemma 47.11.6 (4): the positive-degree ideal-power-torsion cohomology of
the common degree-zero submodule `I.primaryComponent M` vanishes over a Noetherian ring. -/

end NoetherianIdealTorsion

/- Lemma 47.11.6 (5): if `M' = M ⧸ I.primaryComponent M`, then its
degree-zero cohomology supported on `V(I)` vanishes. -/

/- Lemma 47.11.6 (6): for `p > 0`, quotienting `M` by its common degree-zero
local-cohomology submodule `I.primaryComponent M` does not change degree-`p`
cohomology supported on `V(I)`. -/

/- Lemma 47.11.6 (7): the positive-degree cohomology supported on `V(I)` of
the common degree-zero submodule `I.primaryComponent M` vanishes. -/

end CategoryTheory.DerivedCategory.LocalCohomology
