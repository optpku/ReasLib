/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Additivity of restriction along open immersions

Restriction along an open immersion of schemes is an additive functor on sheaves of
modules. The instance `AlgebraicGeometry.Scheme.Modules.restrictFunctor_additive`
uses the natural isomorphism between restriction and pullback along the open immersion
to transfer additivity from pullback.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Restriction of module sheaves along an open immersion is additive. -/
instance restrictFunctor_additive {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (restrictFunctor f).Additive :=
  Functor.additive_of_iso (restrictFunctorIsoPullback f).symm

end AlgebraicGeometry.Scheme.Modules
