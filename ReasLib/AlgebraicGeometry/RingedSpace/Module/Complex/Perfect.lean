/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.LocalModel
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Perfect complexes on ringed spaces

Perfectness is the specialization of the ringed-site complex property to the canonical site of
open subsets.  This facade does not import the derived category of module sheaves.
-/

open AlgebraicGeometry
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.CochainComplex

variable {X : RingedSpace.{u}}

/-- Complexes of `𝒪_X`-modules admitting a strictly perfect quasi-isomorphic model. -/
abbrev hasStrictlyPerfectModel :
    ObjectProperty (_root_.CochainComplex (Modules X) ℤ) :=
  SheafOfModules.CochainComplex.hasStrictlyPerfectModel (R := X.ringCatSheaf)

/-- A complex of `𝒪_X`-modules has a strictly perfect quasi-isomorphic model. -/
abbrev HasStrictlyPerfectModel
    (E : _root_.CochainComplex (Modules X) ℤ) : Prop :=
  hasStrictlyPerfectModel (X := X) E

namespace Perfect

end Perfect

end AlgebraicGeometry.RingedSpace.CochainComplex
