/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.ProjectionFormula.ExtRepresentability
public import stacks_project.Chap75.Lemma_75_23_2_Comparison

/-!
# Compatibility for truncated Ext approximation and Ext representation

Functorial maps comparing `Ext^i_{𝒪_X}(E, G ⊗ f^* F)` with hypercohomology of
a perfect approximation on `B`, and functorial isomorphisms representing those
Ext groups by a pseudo-coherent object of `D(𝒪_B)`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived
open AlgebraicGeometry.AlgebraicSpace.Modules
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed ComplexShape DerivedCategory.TStructure
open TopologicalSpace
open scoped CategoryTheory.DerivedCategory.DerivedTensor

universe u

/- Lemma 75.23.3 (1): for every `m`, there is a perfect object `K` of `D(𝒪_B)`
and functorial maps
`Ext^i_{𝒪_X}(E, G ⊗ f^* F) ⟶ H^i(B, K ⊗ᴸ F)`
for `F` quasi-coherent on `B`, compatible with connecting maps, and
isomorphisms for `i ≤ m`. -/

/- Lemma 75.23.3 (2): there is a pseudo-coherent object `L` of `D(𝒪_B)` and
functorial isomorphisms
`Ext^i_{𝒪_B}(L, F) ⟶ Ext^i_{𝒪_X}(E, G ⊗ f^* F)`
for `F` quasi-coherent on `B`, compatible with connecting maps. -/

