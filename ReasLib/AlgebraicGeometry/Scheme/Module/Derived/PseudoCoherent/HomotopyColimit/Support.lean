/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.HomotopyColimit
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Support

/-!
# Support and homotopy colimits of pseudo-coherent complexes

This module reexports the support condition for derived modules, which requires every
cohomology sheaf to be supported on the given subset. It also makes available perfect
and pseudo-coherent complexes and telescope presentations of sequential homotopy colimits.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.TStructure

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

end AlgebraicGeometry.Scheme.ModuleDerived
