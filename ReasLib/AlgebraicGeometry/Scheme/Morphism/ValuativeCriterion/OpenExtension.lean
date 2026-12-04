/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import ReasLib.AlgebraicGeometry.Scheme.GermInjective

/-!
# Valuative criteria and injective germ maps

This module re-exports the valuative criteria for universal closedness,
separatedness, and properness, expressed through existence and uniqueness of
lifts from spectra of valuation rings. It also exposes the germ-injectivity
module concerning affine neighborhoods whose rings of sections inject into
the stalk at a point.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace ValuativeCriterion.Existence

end ValuativeCriterion.Existence

end AlgebraicGeometry
