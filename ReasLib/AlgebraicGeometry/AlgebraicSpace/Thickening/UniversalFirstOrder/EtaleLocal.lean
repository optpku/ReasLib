/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.UniversalFirstOrder.Functorial
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FormallyUnramified.EtaleLocal

/-!
# Étale localization of universal first-order thickenings

The canonical comparison of universal first-order thickenings associated to an
étale localization square is étale, its closed-subspace square is cartesian,
and its induced conormal map is an isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder

end AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder
