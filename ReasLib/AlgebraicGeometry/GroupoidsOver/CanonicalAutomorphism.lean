/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.KaehlerSquareZero
public import ReasLib.AlgebraicGeometry.GroupoidsOver.InfinitesimalDeformation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.MapsIntoAffineOpen
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Canonical infinitesimal automorphisms

The difference between pullback along the universal differential section and
pullback along the first-summand section is an infinitesimal automorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}
variable {A B : CommRingCat.{u}} {σA : Spec A ⟶ S} (v : A ⟶ B)

variable (x y : X.p.Fiber (Over.mk σA))

end AlgebraicGeometry.GroupoidsOver
