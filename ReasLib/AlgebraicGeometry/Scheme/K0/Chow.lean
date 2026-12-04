/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.TotalCap
public import ReasLib.AlgebraicGeometry.Scheme.K0.Support.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.K0.Support.ChernCharacter

/-!
# Grothendieck groups with support and Chow groups

This module re-exports the interfaces for localized Chern classes and rational
Chow groups, the comparison between coherent sheaves and perfect complexes
with prescribed support, and the supported Chern character imports.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators DirectSum TensorProduct Topology

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0'

open AlgebraicGeometry.ChowGroup AlgebraicGeometry.Scheme.K0WithSupport

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
variable {Y : Over S} [LocallyOfFiniteType Y.hom] {Z : Scheme.{u}}
variable (i : Z ⟶ Y.left) [IsClosedImmersion i] [LocallyOfFiniteType (i ≫ Y.hom)]
variable [Scheme.Regular Y.left] [CompactSpace Y.left]

end AlgebraicGeometry.Scheme.K0'
