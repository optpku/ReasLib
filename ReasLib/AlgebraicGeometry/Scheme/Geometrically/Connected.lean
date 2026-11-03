/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# Geometrically connected scheme morphisms

This module characterizes geometric connectedness over a field in terms of
connectedness after every field extension.
-/

@[expose] public section

open CategoryTheory Limits CommRingCat

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k]
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

namespace GeometricallyConnected

end GeometricallyConnected

end AlgebraicGeometry
