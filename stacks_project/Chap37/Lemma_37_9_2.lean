/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Deformation.Perturbation
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

variable {X X' Y Y' : Scheme.{u}}

/- Lemma 37.9.2: an `𝒪_X`-linear map from the pullback of `Ω_{Y/S}` to the conormal
sheaf of `X ⟶ X'` uniquely determines a perturbation of the ambient morphism. -/

