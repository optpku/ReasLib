/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle.Intersection.FlatPullback

/-!
# Cycle intersections and flat pullback

This module reexports the associated-cycle interface for intersections and
flat pullback. The imported interface brings together intersections defined
using associated cycles and flat pullback of associated cycles on varieties.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicCycle

variable {k : Type u} [Field k]
  (X Y : SchemeOverField k) [Variety X] [Variety Y]
  [Scheme.Regular X.left] [Scheme.Regular Y.left]
  (f : X ⟶ Y) [Flat f.left]
  (r s : ℤ)

end AlgebraicGeometry.AlgebraicCycle
