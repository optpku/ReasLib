/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import ReasLib.AlgebraicGeometry.Scheme.StrictTransform.Blowup
import ReasLib.AlgebraicGeometry.Scheme.StrictTransform.EffectiveCartier

/-!
# Composition of strict transforms

This file compares strict transforms along two successive blowups with the strict transform
along their composite.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

namespace Scheme.Modules

end Scheme.Modules

end AlgebraicGeometry
