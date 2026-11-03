/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissage
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.LocalGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.AffineBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension.Operations

/-!
# Base change of a one-step dévissage

This module constructs the canonical pullback of a one-step dévissage along a
pointed morphism with affine source.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.OneStepDevissage

variable {S S' : Scheme.{u}} {X : Over S} {F : X.left.Modules} {s : S}

section

variable [hX : LocallyOfFiniteType X.hom] [hFqc : F.IsQuasicoherent]
  [hFft : F.IsFiniteType]

end

end AlgebraicGeometry.Scheme.Modules.OneStepDevissage
