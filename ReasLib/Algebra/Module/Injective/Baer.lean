/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.Injective

/-!
# Baer's criterion for injective modules

This file states Mathlib's Baer criterion as an equivalence with injectivity on
the left. An `R`-module is injective if and only if every linear map from a
left ideal of `R` into the module extends to a linear map defined on `R`.
-/

@[expose] public section

universe u v

/-- An `R`-module `Q` is injective if and only if every `R`-linear map from an ideal of `R`
to `Q` extends to an `R`-linear map from `R` to `Q`. -/
theorem Module.Injective.iff_baer {R : Type u} [Ring R] {Q : Type v}
    [AddCommGroup Q] [Module R Q] [Small.{v, u} R] :
    Module.Injective R Q ↔ Module.Baer R Q :=
  Module.Baer.iff_injective.symm
