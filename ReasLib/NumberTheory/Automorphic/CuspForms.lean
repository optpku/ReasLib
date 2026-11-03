/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Submodule.Defs
public import ReasLib.NumberTheory.FunctionField.LocalAdele
public import ReasLib.NumberTheory.Automorphic.CuspForm

/-! # Unramified cusp forms with fixed central character -/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme Matrix

noncomputable section

universe u v

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k] [Fintype k]
variable {Λ : Type v} [CommRing Λ] [Invertible (ringChar k : Λ)]
variable (X : SchemeOverField k)
variable [Curve X] [Smooth X.hom]  [GeometricallyIrreducible X.hom]

namespace CuspForms

variable {X}

end CuspForms

end AlgebraicGeometry.SchemeOverField
