/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor
public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernPolynomial.Newton
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
public import ReasLib.AlgebraicGeometry.BivariantClass.OpenRestriction.Completion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Biproduct
public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveBundle.FormulaMap
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveLineFamily
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Conditions
public import ReasLib.AlgebraicGeometry.ChowGroup.TotalFundamental
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Diagonal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Chern character capped on the fundamental class

This file packages the composition `K₀(Vect(X)) ⊗ ℚ → A^*(X) ⊗ ℚ → CH_*(X) ⊗ ℚ` of
the Chern character on vector-bundle K-theory with identity-square cap against `[X]`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChowGroup
open scoped BigOperators DirectSum TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.VectorBundleK0

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
variable (X : Over S)

section

variable [LocallyOfFiniteType X.hom]

/-- The supremum of `|δ_{X/S}|`. -/
noncomputable def relativeDimensionAbsBound
    (hδ : BddAbove (Set.range fun x : X.left ↦
      (X.hom.relativeDimensionFunction δ x).natAbs)) : ℕ :=
  sSup (Set.range fun x : X.left ↦
    (X.hom.relativeDimensionFunction δ x).natAbs)

/-- Chern-degree cutoff covering every codimension that can meet a cycle of degree
in `[-B, B]`, where `B` is `relativeDimensionAbsBound`. -/
noncomputable def chernDegreeBound
    (hδ : BddAbove (Set.range fun x : X.left ↦
      (X.hom.relativeDimensionFunction δ x).natAbs)) : ℕ :=
  2 * relativeDimensionAbsBound δ X hδ

end

end AlgebraicGeometry.Scheme.VectorBundleK0
