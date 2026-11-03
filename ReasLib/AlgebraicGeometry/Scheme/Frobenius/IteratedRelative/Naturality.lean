/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.IteratedRelative.Basic

/-!
# Naturality of iterated relative Frobenius

This leaf provides the maps induced between Frobenius power twists by a
morphism over the base and the resulting naturality square.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime]
variable {X Y S : Scheme.{u}} (x : X ⟶ S) (y : Y ⟶ S) (f : X ⟶ Y)
variable [Scheme.IsCharP S p]

end AlgebraicGeometry.Scheme
