/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ValuativeCriterion.NormalCurve
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversallyClosed.FinitePresentation

/-!
# The normal-curve valuative criterion over a Nagata base

Universal closedness of a quasi-compact morphism between schemes locally of finite type over a
Nagata base can be tested on finite-dimensional relative affine spaces or on punctured normal
integral curves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.NormalCurvePunctureValuativeCriterion

end AlgebraicGeometry.NormalCurvePunctureValuativeCriterion
