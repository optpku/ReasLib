/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.CohomologicalDimension
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/- Lemma 52.19.3: when `cd(A, I) = 1`, the `(2, 3)`-inequalities for a coherent
formal module are equivalent to the strict depth-plus-dimension-plus-distance bound
at every prime of each completed stalk away from the completed closed fibre. -/

end AlgebraicGeometry.Scheme.CoherentFormalModules
