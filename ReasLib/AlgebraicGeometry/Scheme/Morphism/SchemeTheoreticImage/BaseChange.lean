/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Base change of scheme-theoretic images

For a morphism of schemes over `S`, `ImageCommutesWithBaseChange` says that
after any base change to `S'`, the scheme-theoretic image is the closed
subscheme of the new target cut out by the pullback of the original kernel
ideal sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- Formation of the scheme-theoretic image of a relative morphism commutes with every base
change when the image after pullback is defined by the pulled-back kernel ideal sheaf. -/
def ImageCommutesWithBaseChange {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) : Prop :=
  ∀ {S' : Scheme.{u}} (g : S' ⟶ S),
    Scheme.Hom.image (((Over.pullback g).map f).left) =
      (f.left.ker.comap (pullback.fst Y.hom g)).subscheme

end AlgebraicGeometry.Scheme.Hom
