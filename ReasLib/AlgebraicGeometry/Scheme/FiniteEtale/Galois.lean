/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FiberLimits
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FiberColimits
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FiberReflectsIso
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.MonoComplement
public import ReasLib.CategoryTheory.Galois.SetValued
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory

universe u

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {X : Scheme.{u}} [ConnectedSpace X] {K : Type u} [Field K] [IsAlgClosed K]

end AlgebraicGeometry.Scheme.FiniteEtale
