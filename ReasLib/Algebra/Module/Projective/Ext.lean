/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.RingTheory.Noetherian.Basic
public import ReasLib.CategoryTheory.Abelian.Projective.Ext

@[expose] public section

/-!
# Projectivity detected by degree-one Ext

@stack 05CF
@stack 0G8T
-/

open CategoryTheory

universe u v

namespace Module.Projective

variable {R : Type u} [Ring R] [Small.{v} R]

end Module.Projective
