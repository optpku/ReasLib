/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissageOver
public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissageAtAmbientPoint

/-!
# Complete dévissages at ambient points

This module refines a complete dévissage over the image of an arbitrary point by chosen
points and compatible ambient-point one-step dévissages.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

namespace OneStepDevissageAtAmbientPoint

variable {S : Scheme.{u}} {X : Over S} {F : X.left.Modules}
  [LocallyOfFiniteType X.hom] [F.IsQuasicoherent] [F.IsFiniteType] {x : X.left}

namespace IsStage

end IsStage

end OneStepDevissageAtAmbientPoint

namespace CompleteDevissageAtAmbientPoint

end CompleteDevissageAtAmbientPoint

end AlgebraicGeometry.Scheme.Modules
