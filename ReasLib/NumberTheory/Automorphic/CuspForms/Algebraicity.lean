/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.NumberTheory.Automorphic.CuspForms.Finiteness
public import ReasLib.NumberTheory.Automorphic.Hecke
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# Algebraicity of Hecke eigenvalues

This file records algebraicity results for Hecke eigenvalues on fixed-character cusp forms.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u v

namespace AlgebraicGeometry.SchemeOverField.CuspForms

variable {k : Type u} [Field k] [Fintype k]
variable (X : SchemeOverField k)
variable [Curve X] [Smooth X.hom]  [GeometricallyIrreducible X.hom]
variable {Λ : Type v} [Field Λ] [Invertible (ringChar k : Λ)]

end AlgebraicGeometry.SchemeOverField.CuspForms
