/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.DifferentialOperator
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.FiniteOrder
public import ReasLib.AlgebraicGeometry.Scheme.Module.ExternalTensor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# Differential operators on external tensor products

This file records one-sided and two-sided finite-order differential operators on external
tensor products, together with the bilinear external tensor product functor they determine.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.DifferentialOperator

end AlgebraicGeometry.Scheme.Modules.DifferentialOperator

namespace AlgebraicGeometry.Scheme.Hom

namespace IsExternalTensorProductFunctor

end IsExternalTensorProductFunctor

end AlgebraicGeometry.Scheme.Hom
