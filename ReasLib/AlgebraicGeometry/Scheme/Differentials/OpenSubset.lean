/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Restriction of relative differentials on schemes

For opens `U ⊆ X` and `V ⊆ S` such that `f(U) ⊆ V`, the canonical square of open
immersions induces the comparison from the restriction of `Ω_{X/S}` to `Ω_{U/V}`.  This file
owns that concrete comparison and records that it is an isomorphism.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials.OpenSubset

variable {X S : Scheme.{u}} (f : X ⟶ S)
variable (U : X.Opens) (V : S.Opens) (hU : U ≤ f ⁻¹ᵁ V)

/-- The restriction of `f` from `U` to `V`, under the hypothesis `f(U) ⊆ V`. -/
abbrev restrictedMap : U.toScheme ⟶ V.toScheme :=
  X.homOfLE hU ≫ f ∣_ V

end AlgebraicGeometry.Scheme.RelativeDifferentials.OpenSubset
