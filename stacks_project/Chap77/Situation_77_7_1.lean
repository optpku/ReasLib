/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange.IsomorphismFunctor
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Opposite

universe u

variable {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)

variable  (T : SchemeOver B)

-- Source context: injectivity is not preserved by arbitrary base change. Following the scheme
-- analogue, only F_iso is constructed; the other variants are recorded as Mono, Epi, and
-- vanishing conditions on the base-changed map.

/- Situation 77.7.1: the base changes on which `u` is an isomorphism define a
subterminal contravariant functor on schemes over `B`. Injectivity, surjectivity,
and vanishing are recorded as conditions on the base-changed map. -/

