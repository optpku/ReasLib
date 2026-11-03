/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.RankOneReflexive.Section.StalkPower
import Mathlib.Tactic.CrossRefAttribute

/-!
# Affine criterion for a rank-one reflexive section

This file gives a criterion detecting when the isomorphism locus of a section has affine
inclusion.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

namespace RankOneReflexiveSection

end RankOneReflexiveSection

end AlgebraicGeometry.Scheme.Modules
