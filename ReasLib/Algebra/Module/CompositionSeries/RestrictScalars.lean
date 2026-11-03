/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.CompositionSeries.Factor

/-!
# Composition series under restriction of scalars

This file owns the additive length API obtained by viewing a composition
series over an algebra as a filtration over its base ring.

@stack 02M0
-/

@[expose] public section

open scoped BigOperators

universe u v w

namespace Module.CompositionSeries

variable {A : Type u} {B : Type v} {M : Type w}
variable [CommRing A] [Ring B] [Algebra A B]
variable [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

end Module.CompositionSeries
