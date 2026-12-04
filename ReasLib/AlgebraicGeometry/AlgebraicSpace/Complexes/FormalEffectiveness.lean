/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.FormalObjectSystem
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Complexes.Category

/-!
# Formal effectiveness for relatively perfect complexes

This module reexports Noetherian scheme theory, formal systems of compatible
objects over successive affine stages, and the category of relatively perfect
complexes with vanishing negative self-Ext on field-valued fibres. These are the
ingredients for asking whether a compatible system of complexes comes from a
complex over the spectrum of the inverse-limit ring.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Complexes

end AlgebraicGeometry.AlgebraicSpace.Complexes
