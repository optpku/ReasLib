/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.RootsModuleSheaf
public import
  ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.AcyclicAugmentedComparison
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Geometric
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.GeometricSections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow
public import ReasLib.Algebra.Homology.Embedding.Functor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompletedTensorDerived
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommGeometricSource

/-!
# Cardinality of finite coefficient rings

The cardinality of a finite coefficient ring is positive because the ring
contains zero. In particular this holds for the zero ring, whose underlying
set has one element.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace NoncommFiniteCoefficient
variable (R : Type (u + 1)) [Ring R] [Finite R]

/-- A finite ring, including the zero ring, has positive cardinality. -/
theorem card_pos : 0 < Nat.card R :=
  Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)

variable (Y : Scheme.{u})

variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))

end NoncommFiniteCoefficient
