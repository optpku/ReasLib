/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Maps
public import ReasLib.Algebra.Homology.DerivedCategory.Ext.Linear
public import ReasLib.CategoryTheory.Abelian.Projective.FactorThrough
public import ReasLib.CategoryTheory.Linear.IdealProjective.Basic

@[expose] public section

/-!
# Ideal-projectivity and extension groups

@stack 0G92

Ideal-projectivity is equivalent to annihilation of every degree-one extension out of the
object.  The forward implication naturally holds in every positive degree.
-/

open CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext

universe w t v u

namespace CategoryTheory.idealProjective

variable {R : Type t} [Ring R]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C] [HasExt.{w} C]
variable {I : Ideal R} {X : C}

end CategoryTheory.idealProjective
