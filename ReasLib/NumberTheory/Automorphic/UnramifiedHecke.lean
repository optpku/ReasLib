/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import ReasLib.NumberTheory.Automorphic.CuspForm
public import ReasLib.NumberTheory.Automorphic.Eigenform
public import ReasLib.NumberTheory.Automorphic.Hecke

@[expose] public section
open AlgebraicGeometry AlgebraicGeometry.Scheme Matrix
open Finset
noncomputable section
universe u v
namespace AlgebraicGeometry.SchemeOverField
variable {k : Type u} [Field k]
variable {Λ : Type v} [CommRing Λ]
variable (X : SchemeOverField k)
variable [Curve X] [Smooth X.hom]  [GeometricallyIrreducible X.hom]
variable [Fintype k] [Invertible (ringChar k : Λ)]

end AlgebraicGeometry.SchemeOverField
