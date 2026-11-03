/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RLinearModel
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Tensor
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice

/-!
# Comparison of Differential Graded Models

Two compatible generator models of derived quasicoherent modules are compared by derived
tensoring with the cross-Hom differential graded bimodules of their chosen generators.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

section Integral

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
variable (K L : CochainComplex X.toRingedSpace.Modules ℤ)
variable [K.IsKInjective] [L.IsKInjective]

end Integral

end AlgebraicGeometry.Scheme.DerivedQCoh
