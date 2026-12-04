/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Injective
public import ReasLib.Algebra.Module.Injective.DirectSum

/-!
# Polynomial modules and injective dimension

This module re-exports the identification of polynomials with coefficients
in an `R)-module `M` with the scalar extension `R[X] ⊗[R] M`.
It also collects direct sums, change of rings for injective modules, and
the injective dimension API based on vanishing of higher `Ext` groups.
-/

@[expose] public section

open CategoryTheory

universe u v

