/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.StrictlyPerfect
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Mathlib.Algebra.Homology.Additive

/-!
# Perfect complexes on algebraic spaces

Perfectness of complexes of `𝒪_X`-modules and of objects of `D(𝒪_X)` on the small étale
ringed site of an algebraic space.

The generic ringed-site perfectness predicates require `UnivLE` between the site universe and
the ring universe, which fails for the small étale site of an algebraic space. Perfectness
below is the same local strictly perfect quasi-isomorphism condition, stated directly on
complexes of `𝒪_X`-modules and on `D(𝒪_X)`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace CochainComplex

end CochainComplex

namespace ModuleDerived

end ModuleDerived

end AlgebraicGeometry.AlgebraicSpace
