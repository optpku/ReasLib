/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissageOver

/-!
# Complete dévissages at support points

This module refines a complete dévissage over the image of a point by chosen
support points and compatible one-step dévissages at those points.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

namespace OneStepDevissageAt

variable {S : Scheme.{u}} {X : Over S} {F : X.left.Modules}
  [LocallyOfFiniteType X.hom] [F.IsQuasicoherent] [F.IsFiniteType] {x : X.left}

namespace IsStage

end IsStage

end OneStepDevissageAt

namespace CompleteDevissageAt

end CompleteDevissageAt

end AlgebraicGeometry.Scheme.Modules
