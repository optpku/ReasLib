/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.ModuleAbelian
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.ModuleLowerShriek
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent

/-!
# Derived module lower shriek on algebraic-stack sites

The lisse-étale and flat-fppf inclusions induce total left-derived lower-shriek
functors, with degree-zero inputs and integer-degree cohomology objects.

The modules here have coefficient universe `u`, whereas the underlying sites
have object universe `u + 1`. The generic ringed-site derived lower-shriek
construction uses section-universe bounds on the site categories; it therefore
does not directly specialize to this smaller-coefficient convention. These
functors use the standard derived categories of the smaller module categories
and the total left-derived construction on their homotopy categories.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open AlgebraicGeometry.GroupoidsOver CategoryTheory
open ComplexShape RingedSite.Cocontinuous

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

namespace lisseEtaleModuleLowerShriek

end lisseEtaleModuleLowerShriek

namespace flatFppfModuleLowerShriek

end flatFppfModuleLowerShriek

end AlgebraicGeometry.AlgebraicStack
