/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.Preservation
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Whiskering

/-!
# Pullback characterization of relative limit preservation

A transformation of set-valued presheaves on schemes over a base preserves
directed affine limits fiberwise exactly when its comparison squares are
pullbacks.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Over

namespace IsLimitPreserving

end IsLimitPreserving

end AlgebraicGeometry.Scheme.Over
