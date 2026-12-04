/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Restriction

/-!
# Monoidal pullback and open restriction of scheme modules

This module re-exports monoidal pullback of sheaves of modules, which compares pullback of
the structure sheaf and of tensor products with the corresponding operations on the source.
It also re-exports the canonical isomorphism between restricting a pulled-back module to the
inverse image of an open set and pulling back the restricted module along the restricted morphism.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

end AlgebraicGeometry.Scheme.Modules
