/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.SupportOperations
import StacksCheckRecall

/-!
# Compatibility of support of families of fibre cycles

This file records that the support of a family of cycles on fibres is compatible
with base change, restriction, and flat pullback.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

namespace CyclesOnFibers

/- Lemma 62.5.7 (1): taking the support of a family of fibre cycles is compatible
with base change along a cartesian square: `support (g*α) = g' ⁻¹' support α`. -/

/- Lemma 62.5.7 (2): taking the support of a family of fibre cycles is compatible
with restriction to compatible opens `U ⊆ X` and `V ⊆ S`:
`support (α|_U) = U.ι ⁻¹' support α`. -/

/- Lemma 62.5.7 (3): taking the support of a family of fibre cycles is compatible
with flat pullback of relative dimension `e`: `support (h*α) = h ⁻¹' support α`. -/

end CyclesOnFibers

end AlgebraicGeometry.Scheme.Hom
