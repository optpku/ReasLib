/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Factorization through closed subschemes

The primary lift is constructed from ideal containment. Range containment is
a recognition theorem for reduced sources.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- The canonical lift of a scheme morphism through the closed subscheme defined by `Z`. -/
@[stacks 0356 "closed-subscheme lift"]
noncomputable def lift
    {X Y : Scheme.{u}} (Z : X.IdealSheafData) (f : Y ⟶ X) (hZ : Z ≤ f.ker) :
    Y ⟶ Z.subscheme :=
  IsClosedImmersion.lift Z.subschemeι f (Z.ker_subschemeι.le.trans hZ)

end AlgebraicGeometry.Scheme.IdealSheafData
