/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Module.Bimodule.RelativeTensor
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived

/-!
# Finite Tor-dimension over a possibly noncommutative ring

Relative tensor of a right module against a left module, its total left derived functor into
`DerivedCategory (ModuleCat ℤ)`, and the resulting Tor-amplitude predicates on
`DerivedCategory (ModuleCat R)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open Module.Bimodule

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.RelativeTensor

variable {R : Type u} [Ring R]

/-- The abelian group underlying the relative tensor of a right `R`-module with a left
`R`-module. -/
abbrev relativeTensor (N : ModuleCat.{u} Rᵐᵒᵖ) (K : ModuleCat.{u} R) : Type u :=
  RelativeTensor.Product (R := ℤ) (A := R) (M := (N : Type u)) (N := (K : Type u))

/-- A pure tensor in `relativeTensor N K`. -/
def relativeTmul (N : ModuleCat.{u} Rᵐᵒᵖ) (K : ModuleCat.{u} R) (n : N) (k : K) :
    relativeTensor N K :=
  RelativeTensor.tmul (R := ℤ) (A := R) (M := (N : Type u)) (N := (K : Type u)) n k

/-- Balancing relations for `relativeTensor N K`. -/
abbrev relativeTensorRelations (N : ModuleCat.{u} Rᵐᵒᵖ) (K : ModuleCat.{u} R) :=
  RelativeTensor.relations (R := ℤ) (A := R) (M := (N : Type u)) (N := (K : Type u))

end CategoryTheory.DerivedCategory.RelativeTensor

end
