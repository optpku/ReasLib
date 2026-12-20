/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import ReasLib.Algebra.Category.ModuleCat.FiniteProjective
public import ReasLib.CategoryTheory.Abelian.GrothendieckGroup.Property
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Grothendieck Groups of Modules

@stack 00JH

This file specializes the property-indexed Grothendieck-group construction to finitely generated
modules and finitely generated projective modules.  The notation `K0` is a namespace, not a new
unqualified global family of declarations.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.ModuleCat.K0

variable (R : Type u) [Ring R]

/-- The projective Grothendieck group `K₀(R)`. -/
@[stacks 00JH "projective Grothendieck group"]
abbrev projective : Type (max u (v + 1)) :=
  ObjectProperty.GrothendieckGroup (ModuleCat.finiteProjective.{u, v} R)

/-- The class of a finitely generated projective module in `K₀(R)`. -/
@[stacks 00JH "projective Grothendieck class"]
abbrev projectiveOf (M : ModuleCat.FiniteProjective.{u, v} R) : projective.{u, v} R :=
  ObjectProperty.GrothendieckGroup.of (ModuleCat.finiteProjective.{u, v} R) M

/-- The finite-module Grothendieck group `K'_0(R)`. -/
@[stacks 00JH "finite-module Grothendieck group"]
abbrev finite : Type (max u (v + 1)) :=
  ObjectProperty.GrothendieckGroup (ModuleCat.isFG.{v} R)

/-- The class of a finitely generated module in `K'_0(R)`. -/
@[stacks 00JH "finite-module Grothendieck class"]
abbrev finiteOf (M : FGModuleCat.{v} R) : finite.{u, v} R :=
  ObjectProperty.GrothendieckGroup.of (ModuleCat.isFG.{v} R) M

/-- The class of an unbundled finitely generated module in `K'_0(R)`. -/
@[stacks 00JH "unbundled finite-module Grothendieck class"]
abbrev finiteClass (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] : finite.{u, v} R :=
  finiteOf R (FGModuleCat.of R M)

end CategoryTheory.ModuleCat.K0
