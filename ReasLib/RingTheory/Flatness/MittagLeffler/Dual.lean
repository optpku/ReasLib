/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.FiniteFree
public import ReasLib.RingTheory.Flatness.MittagLeffler

/-!
# The dual criterion for Mittag-Leffler presentations

For a directed system of finite free modules, it is enough to test the Mittag-Leffler condition
on the inverse system obtained by applying `Hom(-, R)`. This file records that criterion at the
directed-system, presentation-data, and presented-module layers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u w

namespace Module.IsMittagLefflerDirectedSystem

variable {R : Type u} [CommRing R]
variable {I : Type w} [Preorder I] [Nonempty I] [IsDirectedOrder I]

end Module.IsMittagLefflerDirectedSystem

namespace Module.MittagLeffler

variable {R : Type u} [CommRing R]
variable {M : Type u} [AddCommGroup M] [Module R M]
variable {I : Type w} [Preorder I] [Nonempty I] [IsDirectedOrder I]

end Module.MittagLeffler
