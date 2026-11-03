/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Local
import StacksCheckRecall

@[expose] public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S) (x : X)

/- Definition 29.35.1 (1): unramifiedness at a point is witnessed on compatible affine source
and target neighborhoods. -/

/- Definition 29.35.1 (2): G-unramifiedness at a point is witnessed on compatible affine source
and target neighborhoods. -/

/- Definition 29.35.1 (3): a morphism is unramified exactly when it is unramified at every
source point. -/

/- Definition 29.35.1 (4): a morphism is G-unramified exactly when it is G-unramified at every
source point. -/

end AlgebraicGeometry
