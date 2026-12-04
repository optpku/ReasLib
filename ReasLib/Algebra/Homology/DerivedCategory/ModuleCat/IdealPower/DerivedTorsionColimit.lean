/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.DerivedTorsion
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Quotient
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.RHom
public import ReasLib.CategoryTheory.DerivedCategory.Colimit.Sequential
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Homological.IsOf

/-!
# Derived ideal-power torsion and sequential colimits

This module re-exports derived ideal-power torsion, the inverse system of degree-zero
complexes associated to the quotients `A ⧸ I ^ (n + 1)`, and the derived internal Hom
infrastructure for modules. It also exposes termwise sequential colimits of complexes
as presentations of homotopy colimits when sequential colimits are exact, together
with the intrinsic homotopy colimit interface for homological functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.IdealPowerTorsion

open DerivedCategory DerivedCategory.InternalHom.RHom

end CategoryTheory.ModuleCat.IdealPowerTorsion

end
