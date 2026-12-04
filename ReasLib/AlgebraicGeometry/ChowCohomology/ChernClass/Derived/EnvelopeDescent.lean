/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Complex
public import ReasLib.AlgebraicGeometry.LocalizedChern.DerivedEnvelopeCaps
public import ReasLib.AlgebraicGeometry.BivariantClass.Envelope
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Envelope.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Envelope.Composition

/-!
# Imports for descent of derived Chern classes along envelopes

This module re-exports Chern class operations on complexes together
with the envelope model construction for derived Chern operations.
In the envelope model construction the maps out of the model Chow
groups are proper pushforwards. The remaining imports cover bivariant
envelopes, base change and composition of envelopes, and derived
pullback of modules on ringed spaces.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.ChernClass.Derived

namespace IsDefined

end IsDefined

end AlgebraicGeometry.ChernClass.Derived
