/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Augmentation of simplicial algebras over a fixed algebra

The structure morphisms of a simplicial object of `A`-algebra maps to `B` induce a
morphism of simplicial sets to the constant simplicial set on the carrier of `B`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace CommRingCat.Under

/-- The morphism of simplicial sets assembled from the structure maps of a simplicial object
of `A`-algebra maps to `B`, targeting the constant simplicial set on the carrier of `B`. -/
def overAugmentation {A : CommRingCat.{u}} {B : Under A}
    (P : SimplicialObject (Over B)) :
    P ⋙ Over.forget B ⋙ Under.forget A ⋙ forget CommRingCat ⟶
      (SimplicialObject.const (Type u)).obj B :=
  Functor.whiskerLeft P
    (Functor.whiskerRight (Over.forgetCocone B).ι
      (Under.forget A ⋙ forget CommRingCat))

end CommRingCat.Under
