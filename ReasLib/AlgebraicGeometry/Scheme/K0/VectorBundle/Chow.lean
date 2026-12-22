/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import ReasLib.AlgebraicGeometry.Scheme.K0
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Symmetric
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.LocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Local
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor
public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernPolynomial.Newton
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
