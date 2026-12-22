/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.RootsModuleSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.AcyclicAugmentedComparison
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.GeometricSections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow
public import ReasLib.Algebra.Homology.Embedding.Functor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompletedTensorDerived
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactResidualHomology
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Roots of unity for finite coefficient characters

Only the cardinality of the coefficients is needed to specify the roots of unity.
Both commutative and noncommutative coefficients have the same group of values.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.SchemeOverField

/-- Roots of unity in the algebraic closure, written additively. -/
abbrev characterRootValues {k : Type u} [Field k] (Λ : Type (u + 1)) :=
  Additive (rootsOfUnity (Nat.card Λ) (AlgebraicClosure k))

end AlgebraicGeometry.SchemeOverField
