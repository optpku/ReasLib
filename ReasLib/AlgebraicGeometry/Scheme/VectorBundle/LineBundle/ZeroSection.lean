/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ZeroScheme
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.TensorPower
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Symmetric.Lift
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Affine
public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.LineBundle
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# The zero section of an associated line bundle

This file constructs the algebraic zero section of the relative-spectrum model associated
to an invertible module and its presentation as a regular zero scheme.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedVectorBundle

variable {S : Scheme.{u}} (X : Over S)
variable (ℒ : X.left.Modules) 

end AlgebraicGeometry.Scheme.AssociatedVectorBundle
