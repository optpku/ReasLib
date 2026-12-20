/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback

/-!
# Scheme maps from an opposite-group action

Given a morphism `p : X ⟶ Y` and an action of the opposite group of `G` by
automorphisms of `X` over `Y`, `GaloisDescent.actionHom` extracts the underlying
scheme morphism `X ⟶ X` for each element of `G`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Bicategory

universe u v

namespace AlgebraicGeometry.Scheme.QCoh.GaloisDescent

variable {G : Type v} [Group G] {X Y : Scheme.{u}} (p : X ⟶ Y)
variable (rho : Gᵐᵒᵖ →* Aut (Over.mk p : Over Y))

/-- The automorphism of `X` indexed by `sigma`, obtained from an opposite-group action over
`Y`. -/
def actionHom (sigma : G) : X ⟶ X :=
  (rho (MulOpposite.op sigma)).asIso.hom.left

namespace System

namespace Hom

end Hom

end System

namespace Equivariant

end Equivariant

end AlgebraicGeometry.Scheme.QCoh.GaloisDescent
