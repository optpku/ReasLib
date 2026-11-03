/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.ProjectionFormula.ExtRepresentability.BaseChange

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived
open AlgebraicGeometry.AlgebraicSpace.Modules
open CategoryTheory.DerivedCategory CategoryTheory.Limits
open ComplexShape DerivedCategory.TStructure TopologicalSpace

universe u

/- Remark 75.23.4: the pseudo-coherent complex `L` of Lemma 75.23.3 (B) is
canonically associated to the situation. Formation of `L` is compatible with
base change: for a cartesian square of algebraic spaces, there are canonical
functorial isomorphisms
`Ext^i_{𝒪_{Y'}}(Lg^* L, F') ≅ Ext^i_{𝒪_{X'}}(L(g')^* E, (g')^* G ⊗ (f')^* F')`
for quasi-coherent `F'` on `Y'`. The complex `G` is pulled back termwise, not
by derived pullback. -/

