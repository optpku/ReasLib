/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.Ring.Basic

/-!
# Universe lifts of bundled commutative rings

This module packages universe lifting as a functor on bundled commutative rings.
-/

@[expose] public section

open CategoryTheory

universe u w

namespace CommRingCat

/-- The universe lift of a morphism of bundled commutative rings. -/
def liftedMap {R S : CommRingCat.{u}} (f : R ⟶ S) :
    CommRingCat.of (ULift.{w, u} R) ⟶ CommRingCat.of (ULift.{w, u} S) :=
  CommRingCat.ofHom f.hom.ulift

end CommRingCat
