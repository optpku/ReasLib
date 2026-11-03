/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped SpecOfNotation RingedSpacePicard

universe u

section

variable (X : LocallyRingedSpace.{u})

/- Definition 111.40.7 (1): the Picard group of a locally ringed space is the group of
isomorphism classes of invertible `𝒪_X`-modules under tensor product. -/

end

section

variable (R : Type u) [CommRing R]

/- Definition 111.40.7 (2): for a ring `R`, `Pic(R)` is defined to be `Pic(Spec(R))`. -/

end

