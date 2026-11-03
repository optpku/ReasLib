/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.Module.FinitePresentation.AtPoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.FinitePresentation.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissageAtAmbientPoint
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Finite.Stalk

/-!
# Finite presentation in a one-step dévissage at an ambient point

This file records finite-presentation comparisons associated to a one-step
dévissage whose distinguished source point need not lie in the fibre support.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.OneStepDevissageAtAmbientPoint

variable {S : Scheme.{u}} {X : Over S} {F : X.left.Modules}
  [LocallyOfFiniteType X.hom] [F.IsQuasicoherent] [F.IsFiniteType] {x : X.left}

end AlgebraicGeometry.Scheme.Modules.OneStepDevissageAtAmbientPoint
