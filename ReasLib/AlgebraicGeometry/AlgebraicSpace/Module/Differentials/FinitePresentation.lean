/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Differentials
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation

/-!
# Imports for relative differentials and finite presentation

This module re-exports the relative differentials framework for algebraic spaces and the
theory of quasi-coherent sheaves of modules. It also re-exports the local finite presentation
condition for morphisms of algebraic spaces, defined using étale charts by schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeDifferentials

end AlgebraicGeometry.AlgebraicSpace.RelativeDifferentials
