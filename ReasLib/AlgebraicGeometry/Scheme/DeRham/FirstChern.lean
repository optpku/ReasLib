/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.ClassRepresentative
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms.ChernClass
public import Mathlib.Algebra.Homology.Embedding.Extend

/-!
# Imports for the first de Rham Chern class

This module re-exports the logarithmic-forms approach to the first Chern class of a
line bundle, including the Picard and sheaf-cohomological imports. It also brings in
the derived-category model of the constant integer sheaf placed in degree zero.
-/

@[expose] public section

open CategoryTheory ComplexShape
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {X S : Scheme.{u}} (f : X ⟶ S)

namespace FirstChern

end FirstChern

end AlgebraicGeometry.Scheme.DeRham
