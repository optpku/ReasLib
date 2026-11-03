/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FilteredColimit.CountablyGenerated
public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import ReasLib.CategoryTheory.Functor.TailFactorization.Presentation
public import ReasLib.RingTheory.Flatness.MittagLeffler.TailFactorization
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Countably Generated Mittag-Leffler Modules

This file records the finite-stage approximation API for countably generated Mittag-Leffler
modules, both for a concrete directed presentation and intrinsically for the presented module.
-/

open CategoryTheory CategoryTheory.Limits

universe u v w x

namespace Module.IsMittagLefflerDirectedSystem

variable {R : Type u} [Ring R]
variable {I : Type w} [Preorder I] [Nonempty I] [IsDirectedOrder I]
variable {F : I ⥤ ModuleCat.{v} R} [HasColimit F]

end Module.IsMittagLefflerDirectedSystem

namespace Module.MittagLeffler

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {P : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P]

end Module.MittagLeffler
