/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissageOver
public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissage.BaseChange

/-!
# Base change of complete dévissages

This file constructs the stagewise pullback of a complete dévissage along an affine pointed
base change.  The comparison morphisms are the canonical mates for the cartesian squares.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.CompleteDevissageOver

namespace Stage

variable {S S' : Scheme.{u}} {s : S}

end Stage

variable {S S' X : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {s : S}

variable [h_f : LocallyOfFiniteType f] [h_Fqc : F.IsQuasicoherent]
  [h_Fft : F.IsFiniteType]

end AlgebraicGeometry.Scheme.Modules.CompleteDevissageOver
