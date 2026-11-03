/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.Gluing

/-!
# Morphism properties of pushout gluing

Morphisms from schemes obtained by pushout gluing have the standard local
morphism properties exactly when both component morphisms do.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Pushout.Gluing

variable {X X' Y : Scheme.{u}}
variable (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]

end AlgebraicGeometry.Scheme.Pushout.Gluing
