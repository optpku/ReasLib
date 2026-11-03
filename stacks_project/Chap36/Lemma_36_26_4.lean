/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.TensorPushforward.Flat

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.DerivedCategory
open AlgebraicGeometry.RingedSpace.ModuleDerived
open DerivedTensor.Right.Monoidal
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/- Lemma 36.26.4: for a quasi-compact and quasi-separated morphism `f`, a derived
quasi-coherent object `E`, and a bounded-above degreewise quasi-coherent complex `G` flat over
the base, the canonical morphism from `Lg^* Rf_*(E ⊗ᴸ Q(G))` to the base-changed pushforward
formed using the ordinary termwise pullback of `G` is an isomorphism. -/

end AlgebraicGeometry.Scheme.DerivedQCoh

end
