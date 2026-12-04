/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.DerivedTorsion
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Comparison
public import ReasLib.Algebra.Module.IdealPower.Serre

/-!
# Comparison for derived ideal-power torsion

This module brings together derived ideal-power torsion, the Serre class of modules whose
elements are killed by powers of a finitely generated ideal, and the comparison functor
from the derived category of a weak Serre subcategory to the ambient derived subcategory
with cohomology in that class.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory.CohomologyIn.Comparison

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.IdealPowerTorsion

end CategoryTheory.ModuleCat.IdealPowerTorsion

end
