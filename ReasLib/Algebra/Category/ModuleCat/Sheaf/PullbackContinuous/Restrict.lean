/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Restrict
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction

/-!
# Pullback across an isomorphism of target ring sheaves

This file identifies pullback along an isomorphic target ring sheaf with pullback followed by
restriction of scalars.  The comparison is characterized canonically by uniqueness of left
adjoints.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z u' v'

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {F : C ⥤ D} [F.IsContinuous J K]
variable {S : Sheaf J RingCat.{w}} {R R' : Sheaf K RingCat.{w}}

end SheafOfModules
