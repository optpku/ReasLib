/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Filtration
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Termwise
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.InverseSystem.Positive
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Deligne systems of ideal-power complexes

This module packages the positive ideal-power tower of a bounded termwise coherent complex,
together with its chosen constant restriction along an open immersion.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.IdealPowerComplex

variable {X : Scheme.{u}}

/-- An inequality of positive natural indices induces the corresponding inequality of integer
filtration indices. -/
theorem pnatCast_le {m n : ℕ+} (h : m ≤ n) :
    (((m : ℕ) : ℤ) ≤ ((n : ℕ) : ℤ)) :=
  Int.ofNat_le.mpr h

end AlgebraicGeometry.Scheme.Modules.IdealPowerComplex

namespace AlgebraicGeometry.Scheme.ModuleDerived

namespace DeligneSystem

universe v

variable {X U : Scheme.{v}} (j : U ⟶ X)
variable [IsNoetherian X] [IsNoetherian U] [IsOpenImmersion j]

end DeligneSystem

end AlgebraicGeometry.Scheme.ModuleDerived
