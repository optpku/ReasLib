/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Theory

/-!
# Chern class theory imports for changing the base

This module re-exports the Chern class theory interface for schemes locally of
finite type over a universally catenary base with a dimension function. The
interface brings together completed Chow cohomology, restriction of bivariant
classes, and relative first Chern operations on Chow groups.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass

end AlgebraicGeometry.ChernClass
