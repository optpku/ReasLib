/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Restriction
public import ReasLib.AlgebraicGeometry.ChowGroup.Envelope
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Envelope.BaseChange

/-!
# Bivariant restriction and envelopes

This module brings together bivariant restriction and the Chow descent complex
for envelopes. The complex uses the difference of the pushforwards along the
two projections of the envelope's fiber square. The imports also include the
scheme-theoretic envelope base-change interface.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.BivariantClass

end AlgebraicGeometry.BivariantClass
