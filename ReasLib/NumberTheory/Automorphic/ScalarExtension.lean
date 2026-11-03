/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.GroupWithZero.Invertible
public import Mathlib.FieldTheory.PrimeField
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.NumberTheory.Automorphic.Hecke

/-! # Coefficient extension of fixed-character cusp forms -/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct

noncomputable section

universe u v

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k] [Fintype k]
variable {Λ : Type v} [CommRing Λ] [Invertible (ringChar k : Λ)]
variable {X : SchemeOverField k}
variable [Curve X] [Smooth X.hom]  [GeometricallyIrreducible X.hom]

namespace CuspForms

end CuspForms

end AlgebraicGeometry.SchemeOverField
