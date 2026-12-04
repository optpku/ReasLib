/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Reanchor
public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.ChernCharacter
public import ReasLib.AlgebraicGeometry.ChowGroup.Rational
public import ReasLib.AlgebraicGeometry.ChowGroup.TotalFundamental
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Diagonal

/-!
# A Chern-character degree bound for regular-scheme intersection theory

The definition `chernDegreeBound` converts a finite topological Krull
dimension to a natural number for truncating Chern-character degrees. It
assigns the bound zero when the dimension is bottom, as for the empty space.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators DirectSum TensorProduct Topology

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

/-- A finite Krull dimension supplies a truncation bound for Chern-character degrees. -/
noncomputable def chernDegreeBound {X : Type u} [TopologicalSpace X]
    (hdim : topologicalKrullDim X < ⊤) : ℕ :=
  (fun _ : topologicalKrullDim X < ⊤ =>
    ENat.toNat (WithBot.unbotD (0 : ℕ∞) (topologicalKrullDim X))) hdim

section Regular

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
variable (X : Over S) [LocallyOfFiniteType X.hom] [CompactSpace X.left]
variable [hRegular : Scheme.Regular X.left]
variable [hAffine : IsAffineHom (prod.lift (𝟙 X.left) (𝟙 X.left))]
variable  (hdim : topologicalKrullDim X.left < ⊤)

include hRegular hAffine

end Regular

end AlgebraicGeometry.ChowGroup
