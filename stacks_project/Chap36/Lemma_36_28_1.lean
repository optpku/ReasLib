/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ProjectionFormula.CohomologyComparison

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.DerivedCategory
open RingedSite.Hom RingedSpace.ModuleDerived

noncomputable section

universe u

/- Lemma 36.28.1: under the assumptions of Lemma 36.27.2, the canonical
boundary-compatible comparison from `RΓ(S, K ⊗ᴸ F[0])` to
`RΓ(X, E ⊗ᴸ Q(G• ⊗ f^*F))` induces an isomorphism on every degree of
cohomology for quasicoherent `F`. -/

