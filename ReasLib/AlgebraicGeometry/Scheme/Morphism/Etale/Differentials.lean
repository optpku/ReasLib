/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.AffineExplicit

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials

variable {X₁ X₂ S₁ S₂ : Scheme.{u}}
variable {f : X₂ ⟶ X₁} {g : S₂ ⟶ S₁}
variable {p₁ : X₁ ⟶ S₁} {p₂ : X₂ ⟶ S₂}

end AlgebraicGeometry.Scheme.RelativeDifferentials
