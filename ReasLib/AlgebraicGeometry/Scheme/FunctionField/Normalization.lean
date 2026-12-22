/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.Closure
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiSeparated.LocallyOfFiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.Normal

/-!
# Normalization in finite extensions of function fields

This module provides the canonical map from the spectrum of a function-field extension to an
integral scheme and records finiteness properties of its relative normalization.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.FunctionFieldExtension

/-- The canonical morphism `Spec L ⟶ S` associated to an extension `L` of the function field
of an integral scheme `S`. -/
noncomputable def map
    (S : Scheme.{u}) [IsIntegral S] (L : Type u) [Field L]
    [Algebra S.functionField L] :
    Spec (CommRingCat.of L) ⟶ S :=
  FieldExtension.specMap S.functionField L ≫ S.fromSpecStalk (genericPoint S)

end AlgebraicGeometry.Scheme.FunctionFieldExtension
