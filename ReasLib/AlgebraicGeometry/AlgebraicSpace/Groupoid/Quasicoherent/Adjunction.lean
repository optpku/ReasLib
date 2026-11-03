/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage

/-!
# Pullback–pushforward adjunction on equivariant quasi-coherent modules

Equivariant pullback is left adjoint to equivariant pushforward, obtained by lifting
the module-level adjunction along the object component.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Limits hiding pullback

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

namespace QCoh

variable {S : Scheme.{u}} {B : AlgebraicSpace S}
variable {G H : GroupoidAlgebraicSpace B}

end QCoh

end AlgebraicGeometry.GroupoidAlgebraicSpace
