/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Relative
public import ReasLib.AlgebraicGeometry.BivariantClass.ComponentRestriction
public import ReasLib.AlgebraicGeometry.ChowGroup.FlatPullback
public import ReasLib.AlgebraicGeometry.ChowGroup.Pushforward
public import ReasLib.AlgebraicGeometry.ChowGroup.LocallyFiniteSum
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.OpenImmersion

/-!
# Relative Chow groups and clopen decompositions

This module re-exports the tools for working with relative Chow groups along a
pairwise disjoint cover by open-and-closed subschemes. These include the
inclusions over the base, flat pullback, proper pushforward, and rational
equivalence for locally finite sums.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.BivariantClass.ComponentRestriction (over ι)

noncomputable section

universe u v

namespace AlgebraicGeometry.ChowGroup.Clopen

variable {S : Scheme.{u}} [UniversallyCatenary S]
    (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]

variable {I : Type v} (U : I → X.left.Opens)
    (hclosed : ∀ i, IsClosed (U i : Set X.left))
    (hdisjoint : Pairwise fun i j ↦ Disjoint (U i : Set X.left) (U j : Set X.left))
    (hcover : iSup U = ⊤)

end AlgebraicGeometry.ChowGroup.Clopen
