/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.Algebra.Category.ModuleCat.Tor.Independence

/-!
# Tor independence over a scheme

Two schemes over a common base are Tor independent if, at every pair of points
with the same image, the two stalk rings have vanishing positive-degree Tor over
the stalk ring at that image. Each stalk ring is viewed as a module over the
base stalk via the corresponding structural morphism.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- Two schemes over a common base are Tor independent when their stalk rings at every pair
of compatible points are Tor independent over the corresponding base stalk. -/
def TorIndependentOver {S : Scheme.{u}} (X Y : Over S) : Prop :=
  let X₀ := X.left
  let Y₀ := Y.left
  let f := X.hom
  let g := Y.hom
  let 𝒪X := X₀.presheaf
  let 𝒪Y := Y₀.presheaf
  ∀ (x : X₀) (y : Y₀) (h : f.base x = g.base y),
    ModuleCat.Tor.IsIndependent
      ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj
        (ModuleCat.of (𝒪X.stalk x) (𝒪X.stalk x)))
      (h.symm ▸
        (ModuleCat.restrictScalars (g.stalkMap y).hom).obj
          (ModuleCat.of (𝒪Y.stalk y) (𝒪Y.stalk y)))

end AlgebraicGeometry.Scheme
