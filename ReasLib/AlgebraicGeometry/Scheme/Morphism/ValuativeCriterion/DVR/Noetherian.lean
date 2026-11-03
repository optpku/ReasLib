/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ValuativeCriterion.DVR
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ValuativeCriterion.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversallyClosed.FinitePresentation

/-!
# The DVR-valuative criterion over locally Noetherian schemes

For finite-type morphisms to locally Noetherian schemes, universal closedness can be tested
using either relative affine spaces, arbitrary valuation rings, or discrete valuation rings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.ValuativeCriterion.DVR

end AlgebraicGeometry.ValuativeCriterion.DVR
