/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Quasi-compact opens in inverse limits of schemes

This module re-exports Mathlib's results on inverse limits with affine transition
morphisms. Every quasi-compact open of the limit is the inverse image of a
quasi-compact open at some stage. If two quasi-compact opens at the same stage
have equal inverse images in the limit, their inverse images agree at a later
stage.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Limit

end AlgebraicGeometry.Scheme.Limit
