/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.DerivedEnvelopeCaps
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Reanchor
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Envelope.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Representative.LocallyFree.Pullback
public import ReasLib.AlgebraicGeometry.BivariantClass.Restriction

/-!
# Base change for derived Chern operations on envelope models

This module re-exports the derived Chern operation setting for envelope models,
including stability of envelopes under pullback. It gathers bivariant restriction,
change of base for Chern theory, and derived pullback for perfect complexes and
locally bounded finite locally free representatives.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern.EnvelopeCaps

end AlgebraicGeometry.LocalizedChern.EnvelopeCaps
