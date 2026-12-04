/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-!
# Domains of rational maps

This module re-exports Mathlib's theory of partial maps on dense open subschemes
and rational maps, which identify partial maps that agree on a common dense
open. When the source is reduced and the target is separated, a rational map
has a representative on its largest domain of definition.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.RationalMap

variable {X Y : Scheme}

end AlgebraicGeometry.Scheme.RationalMap
