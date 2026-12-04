/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Bifunctor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.Derived.Coefficients
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.ExternalTensor

/-!
# External products for complexes of differential operators

This module re-exports finite-order differential operators on external tensor
products and the coefficient constructions used with complexes of differential
operators. It also brings together the homological bifunctor machinery,
restriction of presheaf tensors, and sheafification under base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Kunneth

end AlgebraicGeometry.Scheme.Modules.Kunneth

end
