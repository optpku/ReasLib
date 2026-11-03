/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Coherator
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Grothendieck
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

section

/- Proposition 66.32.2 (1): for an algebraic space `X` over a scheme `S`, the category of
quasi-coherent `𝒪_X`-modules is Grothendieck abelian. -/

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

/- Proposition 66.32.2 (2): the inclusion `QCoh.inclusion X : QCoh X ⥤ Modules X` has a right
adjoint. -/

end
