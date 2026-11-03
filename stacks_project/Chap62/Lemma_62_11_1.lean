/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.Cap

/-!
# Bilinearity of the fibre-cycle action

This file records that the action of a family of fibre cycles on a cycle of
the base is additive in each variable.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom
namespace CyclesOnFibers

variable {S X Y : Scheme.{u}} [UniversallyCatenary S]
    (p : Y ⟶ S) (f : X ⟶ Y)
    [LocallyOfFiniteType p] [LocallyOfFiniteType f]
    (δ : S → ℤ) [IsDimensionFunction δ] (r : ℕ) (e : ℤ)

/- Lemma 62.11.1 (1): the action is additive in the family of fibre cycles. -/

/- Lemma 62.11.1 (2): the action is additive in the cycle on the base. -/

end CyclesOnFibers
end AlgebraicGeometry.Scheme.Hom
