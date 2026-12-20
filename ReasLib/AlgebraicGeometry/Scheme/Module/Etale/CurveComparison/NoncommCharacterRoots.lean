/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommFiniteCoefficient
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactResidualHomology
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Roots of unity as character values

For a finite ring `Λ` and a field `k`, `RootValues` gives the additive notation
for the group of `Nat.card Λ`-th roots of unity in an algebraic closure of `k`.
This is the value group for additive characters of finite coefficients.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.Scheme.Etale
noncomputable section
universe u

namespace NoncommCharacterRoots
variable {k : Type u} [Field k]
variable (Λ : Type (u + 1)) [Ring Λ] [Finite Λ]
variable (hΛ : IsUnit (Nat.card Λ : k))

abbrev RootValues := Additive (rootsOfUnity (Nat.card Λ) (AlgebraicClosure k))

variable (M : ModuleCat.{u + 1} Λ)

end NoncommCharacterRoots
