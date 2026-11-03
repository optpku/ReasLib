/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.StrictlyPerfect
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Mathlib.Algebra.Homology.Additive

/-!
# Pseudo-coherent derived modules on algebraic spaces

Pseudo-coherence is expressed by local strictly perfect approximations on the small étale
site, with coefficients in the original universe. These approximations give quasi-coherent
cohomology above the approximation degree and in every degree for pseudo-coherent objects.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace CochainComplex

end CochainComplex

end AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived.PseudoCoherent

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived.PseudoCoherent
