/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Intersection.Regular
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Canonical
public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.Rational
public import ReasLib.AlgebraicGeometry.BivariantClass.Composition
public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.NormalSheaf
public import ReasLib.AlgebraicGeometry.BivariantClass.FlatPullback
public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin
public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Factorization
public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Commutation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalCompleteIntersection.Regular

/-!
# Imports for Gysin maps and intersection theory on regular schemes

This module re-exports Gysin factorizations and the modules for bivariant
composition and commutation. The intersection-theoretic imports include
canonical Chern classes, rational vector-bundle K-theory, and the bound on
Chern-character degrees supplied by finite Krull dimension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators DirectSum TensorProduct Topology

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

open Scheme.Hom Scheme.Hom.VirtualNormalBundle ChowGroup

section Regular

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
variable {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
variable [CompactSpace X.left] [CompactSpace Y.left]
variable [Scheme.Regular X.left] [Scheme.Regular Y.left]
variable [IsAffineHom (prod.lift (𝟙 X.left) (𝟙 X.left))]
variable [IsAffineHom (prod.lift (𝟙 Y.left) (𝟙 Y.left))]
variable (f : X ⟶ Y) (hf : HasGysinMap f)
variable (hXdim : topologicalKrullDim X.left < ⊤) (hYdim : topologicalKrullDim Y.left < ⊤)

end Regular

end AlgebraicGeometry.BivariantClass
