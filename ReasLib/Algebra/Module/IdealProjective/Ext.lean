/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Data.List.TFAE
public import ReasLib.Algebra.Module.ProjectiveFactorIdeal
public import ReasLib.CategoryTheory.Linear.IdealProjective.Ext

@[expose] public section

/-!
# Extension criteria for ideal-projective modules

This file identifies the module-theoretic projective-factor ideal with the category-level
factorisation property and exposes the `Ext¹` criterion both atomically and as the source-facing
three-condition `List.TFAE`.

@stack 0G92
-/

open CategoryTheory
open CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext

universe u v

namespace Module.projectiveFactorIdeal

variable {R : Type u} [CommRing R]
variable {M : ModuleCat.{max u v} R}

end Module.projectiveFactorIdeal

namespace Module.IsIdealProjective

variable {R : Type u} [CommRing R]
variable {I : Ideal R} {M : ModuleCat.{max u v} R}

end Module.IsIdealProjective
