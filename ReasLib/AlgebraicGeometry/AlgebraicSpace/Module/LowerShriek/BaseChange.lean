/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.EtaleBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.LowerShriek

/-!
# Étale base change for lower shriek of modules

A cartesian square of algebraic spaces with étale edges induces a canonical identification
`(j_! F)|_V ≅ jW_!(F|_W)` for module sheaves. The underived comparison is the mate of the
forward pushforward Beck--Chevalley morphism of the flipped square along `j_! ⊣ j^*` and
`j^* ⊣ j_*`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules CategoryTheory.Limits CategoryTheory.Functor

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X' X Y' Y : AlgebraicSpace S}
variable {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
variable [Etale f] [Etale f'] [Etale g] [Etale h]

end AlgebraicGeometry.AlgebraicSpace.Modules
