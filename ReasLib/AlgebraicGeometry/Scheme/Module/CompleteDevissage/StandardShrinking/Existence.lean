/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissage.StandardShrinking
public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissageAtAmbientPoint.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissage.StandardShrinking.Existence

/-!
# Existence of standard shrinkings of complete dévissages

This module provides complete standard shrinkings with prescribed control over the
base, terminal model, or source open. The output `StandardShrinking` records rank
preservation and the canonical restriction formula for every comparison map,
including the terminal one.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.CompleteDevissageAtAmbientPoint.StandardShrinking

variable {S X : Scheme.{u}} {f : X ⟶ S} {F : X.Modules}
  [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] {x : X}

end AlgebraicGeometry.Scheme.Modules.CompleteDevissageAtAmbientPoint.StandardShrinking
