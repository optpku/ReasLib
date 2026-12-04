/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Pushout.AdmissibleSpan.Existence

/-!
# Pushout imports for closed immersions

This module re-exports the admissible-span existence module, bringing together
the admissibility conditions on scheme spans and the structure sheaf API for
pushouts. For a span with two closed immersions, the integrality and affine-open
fiber conditions follow from the properties of the second closed immersion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Pushout.ClosedImmersion

end AlgebraicGeometry.Scheme.Pushout.ClosedImmersion
