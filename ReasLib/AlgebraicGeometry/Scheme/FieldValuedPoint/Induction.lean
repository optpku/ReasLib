/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.FieldValuedPoint
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

/-!
# Field-valued points, inverse limits, and thickenings

This module re-exports the category of field-valued points of a scheme, including
the residue-field representatives and the morphisms that express domination.
It also exposes the inverse-limit theory for schemes with affine transition
maps and the category of scheme thickenings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
