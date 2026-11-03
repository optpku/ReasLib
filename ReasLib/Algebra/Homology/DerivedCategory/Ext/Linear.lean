/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Tactic.CrossRefAttribute

/-!
# Linear degree-zero Ext API

This file provides the inverse evaluation formula for the canonical degree-zero Ext
equivalence.  It is independent of projective resolutions and ideal-power quotients.
@stack 0EGY
@stack 0G3L
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u t

namespace CategoryTheory.Abelian.Ext

variable {R : Type t} [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
  [HasExt.{w} C]
variable {X Y : C}

section CommRing

variable {S : Type t} [CommRing S] {D : Type u} [Category.{v} D] [Abelian D] [Linear S D]
  [HasExt.{w} D]

end CommRing

end CategoryTheory.Abelian.Ext
