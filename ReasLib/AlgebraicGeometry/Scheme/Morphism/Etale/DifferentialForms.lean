/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.ExteriorPower.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Differentials

/-!
# Relative differential forms and étale morphisms

This module re-exports base change for relative differential forms, the exterior powers
of the sheaf of relative Kähler differentials. It also exports the affine comparison
of relative differentials in commutative squares with étale horizontal maps.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials

variable {X' X S' S : Scheme.{u}}
variable {f : X' ⟶ X} {g : S' ⟶ S} {h : X ⟶ S} {h' : X' ⟶ S'}

end AlgebraicGeometry.Scheme.RelativeDifferentials
