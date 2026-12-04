/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Adjunction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.BaseChange.RightAdjoint
public import ReasLib.CategoryTheory.DerivedCategory.Limit.CountableCoproduct
public import ReasLib.RingTheory.DualNumber.Finiteness
public import ReasLib.RingTheory.DualNumber.Residue
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Tools for open restriction of derived adjoints

This module reexports the affine description of complexes with quasicoherent
cohomology, their derived adjunctions and base change tools, and results on
countable coproducts in derived categories. It also collects finiteness results
for modules and dual numbers, the residue quotient of the dual numbers by
`(ε)`, and the theory of finite scheme morphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped DualNumber

-- Use the available coproducts before searching for colimits via the indexing category.
attribute [local instance 2000] hasColimitOfHasColimitsOfShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
