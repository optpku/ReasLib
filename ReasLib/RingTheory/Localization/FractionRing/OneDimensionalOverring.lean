/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# One-dimensional local overrings in a fraction field

This leaf owns the neutral intermediate-overring existence statement used by finite
valuation-domination arguments.  The output records only the local, dimension-one,
essentially-finite-type structure; a later owner may use it to build a normalization,
but no normalization or valuation witness is part of this API.
-/

@[expose] public section

universe u v

namespace FractionRing

variable {R : Type u} {K : Type v}
variable [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]

end FractionRing
