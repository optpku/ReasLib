/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommFiniteCoefficient
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.GeometricTraceCharacter
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.GeometricResidualHomology
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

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
