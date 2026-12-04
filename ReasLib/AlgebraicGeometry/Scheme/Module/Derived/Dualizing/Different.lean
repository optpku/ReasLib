/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek.Assignment
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek.Dualizing
public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver.Base
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.Different.Gorenstein
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.Different.GenericEtale

/-!
# The different and exceptional inverse image

This module re-exports the compactification factorization and exceptional inverse image
framework for separated morphisms of finite type. It also exposes the relative dualizing
sheaf modules on the different in the Gorenstein and generically étale settings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory SheafOfModules
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.RingedSpace.ModuleDerived
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace NewUpperShriekAssignment

end NewUpperShriekAssignment
end Scheme
end AlgebraicGeometry
